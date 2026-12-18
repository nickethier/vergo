package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"

	"github.com/nickethier/vergo/internal/conform"
)

func loadDomain(root, path, admit string) (*conform.Domain, error) {
	if path == "" {
		if admit != "" {
			return nil, fmt.Errorf("-admit requires -domain")
		}
		return nil, nil
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return nil, err
	}
	defer dir.Close()
	data, err := dir.ReadFile(path)
	if err != nil {
		return nil, err
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	var d conform.Domain
	if err := dec.Decode(&d); err != nil {
		return nil, err
	}
	if dec.Decode(new(any)) != io.EOF {
		return nil, fmt.Errorf("trailing domain data")
	}
	if admit != "" {
		src, err := dir.ReadFile(admit)
		if err != nil {
			return nil, err
		}
		if len(bytes.TrimSpace(src)) == 0 {
			return nil, fmt.Errorf("empty admission module")
		}
		d.Admission = string(src)
	}
	return &d, nil
}
