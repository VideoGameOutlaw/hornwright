CC ?= cc
CFLAGS ?= -O2 -g
WARN = -std=c11 -D_GNU_SOURCE -Wall -Wextra $(WERROR)
UNAME := $(shell uname -s)
ifeq ($(UNAME),Darwin)
LDFLAGS += -Wl,-adhoc_codesign
endif
B ?= build
SRC = mem big arith term gc compile db vm read write stream terms atoms control regin main
OBJ = $(SRC:%=$(B)/%.o)
LIBS = $(wildcard lib/*.pl)

all: $(B)/hornwright
$(B)/embed: tools/embed.c
	@mkdir -p $(B)
	$(CC) -O1 -std=c11 -Wall -Wextra -o $@ $< $(LDFLAGS)
$(B)/libtext.h: $(LIBS) $(B)/embed
	$(B)/embed $(LIBS) > $@
$(B)/%.o: src/%.c src/hw.h src/ops.h $(B)/libtext.h
	$(CC) $(WARN) $(CFLAGS) -I$(B) -c -o $@ $<
$(B)/hornwright: $(OBJ)
	$(CC) $(CFLAGS) -o $@ $(OBJ) $(LDFLAGS) -lm -lpthread
PYTHON ?= python3
CASES ?= 2500
SEEDS ?= 1 2 3
test: $(B)/hornwright
	$(B)/hornwright tests/iso/run.pl -g true < /dev/null
	$(PYTHON) tests/suites.py $(B)/hornwright
	for s in $(SEEDS); do $(PYTHON) tests/oracle/diff.py $(B)/hornwright $$s $(CASES) || exit 1; done
	$(PYTHON) tests/oracle/diff.py $(B)/hornwright 99 150 --stress
clean:
	rm -rf build build-asan
asan:
	$(MAKE) B=build-asan CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer"
.PHONY: all clean asan test
