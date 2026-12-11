#!/bin/sh
# Exercise discovery with isolated fixtures so package computations never run.
set -eu

repo=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
mkdir -p "$repo/_worktrees"
scratch=$(mktemp -d "$repo/_worktrees/test-selection.XXXXXX")
trap 'rm -rf "$scratch"' 0
trap 'exit 1' 1 2 15

mkdir -p "$scratch/Tests/slow" "$scratch/examples/slow" "$scratch/scripts"
cp "$repo/Makefile" "$repo/run_tests.m" "$scratch/"
cp "$repo/scripts/no_dup_test_basenames.sh" "$scratch/scripts/"
printf 'SetColumns(0);\n' > "$scratch/config.m"
for file in Tests/ordinary.m Tests/_disabled_test.m \
    examples/example.m examples/_disabled_example.m \
    Tests/slow/slow_test.m Tests/slow/_disabled_slow_test.m \
    examples/slow/slow_example.m examples/slow/_disabled_slow_example.m; do
    printf 'assert 2 + 2 eq 4;\n' > "$scratch/$file"
done
cd "$scratch"
failed=0

check_selection() {
    name=$1
    actual=$2
    shift 2
    expected=$(printf '%s\n' "$@" | sort)
    if [ "$actual" != "$expected" ]; then
        printf '%s\nExpected:\n%s\nSelected:\n%s\n' "$name" "$expected" "$actual" >&2
        failed=1
    fi
}

check_make() {
    target=$1
    shift
    make --no-print-directory -sn "$target" > make.log
    actual=$(sed -n 's/^magma -b filename:=\([^ ]*\).*/\1/p' make.log | sort)
    check_selection "make $target" "$actual" "$@"
}

check_runner() {
    name=$1
    option=$2
    shift 2
    if [ -n "$option" ]; then
        magma -b "$option" exitsignal:= run_tests.m
    else
        magma -b exitsignal:= run_tests.m
    fi > runner.log 2>&1 || { cat runner.log >&2; exit 1; }
    actual=$(sed -n 's/^\(Tests\/[^:]*\.m\|examples\/[^:]*\.m\): Success!.*/\1/p' runner.log | sort)
    check_selection "$name" "$actual" "$@"
}

check_make check Tests/ordinary.m examples/example.m
check_make check-slow Tests/slow/slow_test.m examples/slow/slow_example.m
check_make check/_disabled_test.m Tests/_disabled_test.m
check_make debug/_disabled_example.m examples/_disabled_example.m
check_make check/slow/_disabled_slow_test.m Tests/slow/_disabled_slow_test.m

check_runner 'runner default' '' Tests/ordinary.m examples/example.m
check_runner 'runner empty target' target:= Tests/ordinary.m examples/example.m
check_runner 'runner explicit filename' filename:=Tests/_disabled_test.m Tests/_disabled_test.m
check_runner 'runner explicit slow filename' filename:=examples/slow/_disabled_slow_example.m examples/slow/_disabled_slow_example.m
check_runner 'runner explicit target' target:=_disabled \
    Tests/_disabled_test.m examples/_disabled_example.m \
    Tests/slow/_disabled_slow_test.m examples/slow/_disabled_slow_example.m
check_runner 'runner slow target' target:=slow/ \
    Tests/slow/slow_test.m Tests/slow/_disabled_slow_test.m \
    examples/slow/slow_example.m examples/slow/_disabled_slow_example.m

exit "$failed"
