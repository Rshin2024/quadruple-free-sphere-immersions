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

.PHONY: essay
essay: essay.pdf

essay.pdf: essay.tex
	tectonic essay.tex

.PHONY: statement
statement:
	cd formal && lake env lean -DwarningAsError=true ../checks/ReadStatement.lean
