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
