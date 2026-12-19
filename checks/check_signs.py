#!/usr/bin/env python3
"""Exact arithmetic checks for Sections 6-8 of the proposed proof.

Run: python3 check_signs.py   (Python >= 3.9, standard library only)

Instead of normalizing rounded vectors or sampling a movie, this computes
the simultaneous intersections of four spheres by subtracting equations.
It then differentiates the three retained equations to test which sphere
can be omitted. All arithmetic is rational. It checks the finite signs
and counts only. The geometric regular homotopies require the argument
in the paper.

Use the rectangle |v| <= d, |u| <= 130 d around (u,v)=(0,0), instead
of a circular loop. Its four corners can be rounded away from events.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from collections import Counter

labels = (1, 2, 3, 4, 5)
origin = (F(0), F(0), F(0))
d = F(1, 10**8)
centers = {i:(F(i), F(i*i), F(-i**3)) for i in labels}

def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def times(t,a):
    return tuple(t*x for x in a)

def solve(matrix, rhs):
    """Gaussian elimination. A missing pivot would invalidate the test."""
    m = [list(row)+[F(z)] for row,z in zip(matrix,rhs)]
    n = len(m)
    for j in range(n):
        pivot = next(k for k in range(j,n) if m[k][j])
        m[j],m[pivot] = m[pivot],m[j]
        m[j] = [x/m[j][j] for x in m[j]]
        for k in range(n):
            if k != j:
                m[k] = list(sub(m[k],times(m[k][j],m[j])))
    return tuple(row[-1] for row in m)

def residual(X,i,u,v):
    c = centers[i]
    r2 = dot(c,c) + u + v*i**4
    check(r2 > 0, 'invalid squared radius')
    return dot(sub(X,c),sub(X,c)) - r2

def event(I,v):
    """Solve for X and u at a fixed v, using spatial differences."""
    i = I[0]
    X = solve([times(2, sub(centers[j], centers[i])) for j in I[1:]],
              [v*(i**4-j**4) for j in I[1:]])
    u = residual(X,i,F(0),v)
    check(all(residual(X,j,u,v)==0 for j in I), 'not simultaneous')
    return X,u

def outside_choices(I,X,side):
    """side=+1 for nearby larger u, -1 for smaller u at fixed v."""
    ans = []
    for j in I:
        n = {k:times(2,sub(X,centers[k])) for k in I}
        DX = solve([n[k] for k in I if k!=j],[side]*3)
        deriv = dot(n[j],DX)-side
        check(deriv!=0,'non-transverse event')
        if deriv>0:
            ans.append(j)
    check(len(ans)==2, 'expected two outside choices')
    return ans

def four_test():
    I = labels[:4]
    X,u = event(I,F(0))
    check(X==origin and u==0,'four-sphere base event')
    left,right = (outside_choices(I,X,t) for t in [-1,1])
    check(sorted(left+right)==list(I),'choices should be complementary')
    for m in (1,2,3):
        check(any(len(set(K).intersection(left))==1 for K in combinations(I,m)),
              'unable to mix bubble signs for this m')
    print('Four spheres, eligible labels on either side:',left,right)

def five_test():
    events=[]
    for i in labels:
        I = tuple(k for k in labels if k!=i)
        # Difference equations make X linear in v. The exact u is
        # u = slope*v + |X|^2. Check both side walls of the rectangle.
        pair=[]
        for v in (-d,d):
            X,u = event(I,v)
            check(u==prod(I)*v+dot(X,X),'incorrect crossing formula')
            check(abs(v)*prod(I)+dot(X,X)<130*d,'event on u boundary')
            check(abs(X[0])<F(1,4) and abs(X[1])<F(1,4) and X[2]>-1,
                  'upward ray clearance or monotonicity failed')
            residual_i = residual(X,i,u,v)
            check(residual_i!=0,'unintended quintuple')
            pair.append(residual_i)
            events.append((i,I,v,X,u,residual_i<0))
        check(pair[0]==-pair[1],'missing sphere did not switch')
    check(len(set((v,u) for _,_,v,_,u,_ in events))==10,'nonisolated crossings')
    total=0
    for M in range(1,5):
        for negs in combinations(labels,M):
            negatives=set(negs)
            for direction in (-1,1):
                counts=Counter()
                for i,I,v,X,u,inside in events:
                    side=direction if v>0 else -direction
                    choices=outside_choices(I,X,side)
                    admitted=[]
                    for j in choices:
                        arms=set(I)-{j}
                        m=len(set(I)&negatives)
                        if inside:
                            if i in negatives:
                                if not (arms-negatives):
                                    continue
                                m+=1
                            else:
                                if not (arms&negatives):
                                    continue
                                m-=1
                        admitted.append(m)
                    check(admitted and len(set(admitted))==1,'incompatible choices')
                    counts[admitted[0]]+=1
                check(counts==Counter({M:5,M-1:5}),'incorrect adjacent pair')
                total+=1
    print('Five spheres: 10 distinct transverse crossings.')
    print('Verified',total,'assignment/direction cases, with 5 occurrences of each index M and M-1.')

if __name__=='__main__':
    four_test()
    five_test()
