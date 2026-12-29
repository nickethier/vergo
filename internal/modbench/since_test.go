package main

import (
	"strings"
	"testing"
	"time"
)

func TestSlower(t *testing.T) {
	scan := func(path, reason string, before, now time.Duration) comparison {
		return comparison{module{Path: path, Slower: reason}, cost{time: before}, cost{time: now}}
	}
	err := slower("v1", []comparison{
		scan("example.org/same", "", 10*time.Second, 12*time.Second),
		scan("example.org/faster", "", 10*time.Second, 5*time.Second),
		scan("example.org/slow", "", 10*time.Second, 20*time.Second),
		scan("example.org/explained", "it reads more", 10*time.Second, 20*time.Second),
	})
	if err == nil || !strings.Contains(err.Error(), "example.org/slow takes 20.0 s, 2.00 times the 10.0 s of v1") {
		t.Errorf("a scan that takes twice as long gives %v", err)
	} else if strings.Contains(err.Error(), "\n") {
		t.Errorf("only one module is too slow, but the error is %v", err)
	}
}

func TestScanTimePins(t *testing.T) {
	if _, err := readPins("../../" + timeFile); err != nil {
		t.Error(err)
	}
}
