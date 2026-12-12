#!/bin/sh
set -eu
cd "$(dirname "$0")"
export GOWORK=off
go version
go run .
