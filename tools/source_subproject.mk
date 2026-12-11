# Build a source subproject in its own artifact tree.
COQMAKEFILE ?= rocq makefile
COQCHK ?= rocq check
COQTOP ?= rocq repl
BUILD_ROOT ?= $(abspath ../_build)
BUILD_DIR ?= $(BUILD_ROOT)/$(notdir $(CURDIR))
BUILD_DIR := $(abspath $(BUILD_DIR))
BUILD_UMASK ?= 0022
LOADPATH := $(shell sed -n '/^-[QR] /p' _CoqProject)
THEORIES := $(filter theories/%.v,$(shell cat _CoqProject))
MODULES := $(subst /,.,$(patsubst theories/%.v,$(PROJECT)/%,$(THEORIES)))

.DEFAULT_GOAL := all
.PHONY: all prepare-build check audit

prepare-build:
	umask $(BUILD_UMASK); python3 -B ../tools/subproject_build.py \
	  --build-dir "$(BUILD_DIR)" --coqmakefile "$(COQMAKEFILE) -docroot $(PROJECT)" prepare

all: prepare-build
	umask $(BUILD_UMASK); $(MAKE) -C "$(BUILD_DIR)" -f Makefile.coq all

check: all
	cd "$(BUILD_DIR)" && $(COQCHK) -silent $(LOADPATH) $(MODULES)

audit: prepare-build
	umask $(BUILD_UMASK); $(MAKE) -C "$(BUILD_DIR)" -f Makefile.coq $(THEORIES:.v=.vo)
	cd "$(BUILD_DIR)" && $(COQTOP) -quiet -batch $(LOADPATH) -l tests/Assumptions.v
