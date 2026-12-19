#!/usr/bin/env python3
"""Supplementary exact algebra checks. Run with Python 3.9+.
No external dependencies. These checks do not verify regular homotopies.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from check_signs import labels, event, residual, d, check, times, sub, dot

def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))

def test_stem():
    # Each p is a projection of a degree-two curve. The distances squared
    # below have degree <=4. A determinant has degree <=5. Agreement at
    # six different rational inputs proves each polynomial identity.
    for z in map(F, (-2,-1,0,1,2,3)):
        c = (z*z,0,z)
        v = []
        for sign in (1,-1):
            axis = (sign,1,1)
            p = sub(c,times(dot(c,axis)/dot(axis,axis),axis))
            check(dot(p,p)==F(2,3)*z*z*(1-sign*z+z*z), 'distance identity')
            v.append(p)
        w = cross(*v)
        check(dot(w,(1,0,-2*z)) == -2*z**3*(4*z*z+5)/9, 'first determinant')
        check(dot(w,(0,1,0)) == 4*z*z*(1-z*z)/9,'second determinant')
    print('A1: the distance and determinant polynomial identities hold.')

def test_sectors():
    # In y-coordinates the spatial slice is sum y_i = 0. A balanced
    # pattern has exactly two negative coorientations. Every feasible
    # one must allow at least one omission on the earlier slice.
    counts = Counter()
    for coeffs in product((1,-1),repeat=4):
        num = 0
        for inward in combinations(range(4),2):
            signs = [-1 if i in inward else 1 for i in range(4)]
            ys = [a*b for a,b in zip(coeffs,signs)]
            if len(set(ys))==1:
                continue
            y = [sign*ys.count(-sign) for sign in ys]
            check(sum(y)==0, 'balanced position')
            check(all(k*h*s>0 for k,h,s in zip(y,coeffs,signs)),'side signs')
            choices = [i for i in range(4) if y[i]<0]
            check(choices and all(-coeffs[i]==signs[i] for i in choices),
                  'earlier omissions')
            num += 1
        counts[num]+=1
    check(counts==Counter({6:10,4:6}),'sector count')
    print('B2: all 16 coorientation patterns admit balanced choices.')

def test_alternation():
    # Independent geometric test: solve for each event and use the
    # actual residual of the missing sphere. Follow a small rectangle.
    windings=[]
    for v in (d,-d):
        half=[]
        for i in labels:
            I=tuple(j for j in labels if j!=i)
            X,u=event(I,v)
            signed=residual(X,i,u,v) * (-1 if i in (2,4) else +1)
            check(signed!=0,'missing sheet')
            half.append((u,int(signed<0)))
        windings.extend(w for _,w in sorted(half,reverse=(v<0)))
    check(windings==[1]*5+[0]*5,'B3: incorrect order')
    print('B3: winding numbers in traversal order:',windings)

if __name__=='__main__':
    test_stem()
    test_sectors()
    test_alternation()
