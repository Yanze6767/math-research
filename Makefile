# Rebuild the finite checks. No network access is required.
PYTHON ?= python3
CXX ?= c++
CXXFLAGS ?= -O3 -Wall -Wextra -pedantic
XELATEX ?= xelatex
.PHONY: check check-binomial check-forest check-ternary pdf

check: check-binomial check-forest check-ternary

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

pdf: | build
	@set -e; for name in binomial forest ternary; do \
	  mkdir -p build/$$name; \
	  for pass in 1 2; do \
	    $(XELATEX) -no-shell-escape -halt-on-error -interaction=nonstopmode \
	      -output-directory=build/$$name $$name/proof.tex > build/$$name/compile.txt || \
	      { tail -n 40 build/$$name/compile.txt; exit 1; }; \
	  done; \
	  cp build/$$name/proof.pdf $$name/proof.pdf; \
	done
