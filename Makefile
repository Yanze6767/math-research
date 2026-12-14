# Rebuild the finite checks. No network access is required.
PYTHON ?= python3
CXX ?= c++
CXXFLAGS ?= -O3 -Wall -Wextra -pedantic
XELATEX ?= xelatex
NOTES := binomial forest ternary partitions quadratic
# Set PDF timestamp to the revision date of this collection (2026-12-14 UTC).
SOURCE_DATE_EPOCH ?= 1797206400
.PHONY: check check-binomial check-forest check-ternary check-partitions check-quadratic pdf $(addprefix pdf-,$(NOTES))

check: check-binomial check-forest check-ternary check-partitions check-quadratic

build:
	mkdir -p build

check-binomial: | build
	$(PYTHON) binomial/check.py > build/binomial.txt
	diff -u binomial/checks.txt build/binomial.txt
	@echo "Binomial checks passed."

build/%: forest/%.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -lgmpxx -lgmp -o $@

check-forest: build/verify build/product
	$(PYTHON) forest/bounds.py > build/forest.txt
	./build/verify build/counts.txt >> build/forest.txt
	./build/product < build/counts.txt >> build/forest.txt
	diff -u forest/checks.txt build/forest.txt
	@echo "Forest checks passed, including 18,000 pairs from two expansions."

build/audit: ternary/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -lgmpxx -lgmp -o $@

check-ternary: build/audit
	$(PYTHON) ternary/check.py build/witnesses.txt > build/ternary.txt
	./build/audit ternary/patterns.txt build/witnesses.txt >> build/ternary.txt
	diff -u ternary/checks.txt build/ternary.txt
	@echo "Ternary checks passed with independent word enumeration."

build/partition-audit: partitions/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -lgmpxx -lgmp -o $@

check-partitions: build/partition-audit
	$(PYTHON) partitions/check.py build/partition-counts.txt > build/partitions.txt
	./build/partition-audit < build/partition-counts.txt >> build/partitions.txt
	diff -u partitions/checks.txt build/partitions.txt
	@echo "Double partition checks passed."

build/quadratic-audit: quadratic/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-quadratic: build/quadratic-audit
	$(PYTHON) quadratic/check.py build/quadratic-examples.txt > build/quadratic.txt
	diff -u quadratic/examples.txt build/quadratic-examples.txt
	./build/quadratic-audit < build/quadratic-examples.txt >> build/quadratic.txt
	diff -u quadratic/checks.txt build/quadratic.txt
	@echo "Quadratic checks passed."

pdf: $(addprefix pdf-,$(NOTES))

$(addprefix pdf-,$(NOTES)): pdf-%: | build
	@mkdir -p build/$*
	@set -e; for pass in 1 2; do \
	  SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=1 \
	    $(XELATEX) -no-shell-escape -halt-on-error -interaction=nonstopmode \
	      -output-directory=build/$* $*/proof.tex > build/$*/compile.txt || \
	      { tail -n 40 build/$*/compile.txt; exit 1; }; \
	done
	@cp build/$*/proof.pdf $*/proof.pdf
