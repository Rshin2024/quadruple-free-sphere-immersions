.PHONY: paper check

paper: paper.pdf

paper.pdf: paper.tex
	tectonic paper.tex

check:
	python3 -B checks/check_local.py
	python3 -B checks/check_signs.py
	python3 -B checks/audit_checks.py

.PHONY: relations
relations:
	cd lean && lean -DwarningAsError=true ../checks/Relations.lean

.PHONY: prepare-lean verify-lean
prepare-lean:
	cd formal && lake update && lake exe cache get

verify-lean:
	cd formal && lake env python3 -B verify.py --fresh

.PHONY: check-statement
check-statement:
	cd formal && lake build SphereProgress
	cd formal && lake env lean -DwarningAsError=true -R ../checks -o .lake/build/lib/lean/Statement.olean ../checks/Statement.lean
	cd formal && lake env leanchecker -v --fresh Statement
