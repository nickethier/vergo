package shop

import (
	"errors"
	"fmt"
	"io/fs"
)

func RuleMissingNotRetried(err error) bool {
	return !errors.Is(err, ErrNoParcel) || !ShouldRetry(err)
}

func RuleWrapKeepsRetry(err error) bool {
	return err == nil || ShouldRetry(fmt.Errorf("deliver: %w", err)) == ShouldRetry(err)
}

func RuleEveryFailureRetried(err error) bool {
	return err == nil || ShouldRetry(err)
}

func RuleFindParcelError(ids []int, id int) bool {
	err := FindParcel(ids, id)
	return err == nil || errors.Is(err, ErrNoParcel)
}

func RuleParcelStatus(ids []int, id int) bool {
	s := ParcelStatus(ids, id)
	return s == 200 || s == 404
}

func RuleWrongFieldNamed(name, street string) bool {
	return (WrongField(CheckRecipient(name, street)) == "name") == (name == "")
}

func RuleWrongFieldWrapped(field string) bool {
	return WrongField(fmt.Errorf("order: %w", &FieldError{Field: field})) == field
}

func RuleClosedDepot(ids []int, id int) bool {
	var step *StepError
	err := Dispatch(ids, id, false)
	return errors.Is(err, ErrDepotClosed) && errors.As(err, &step) && step.Step == "load"
}

func RuleDispatchKeepsReason(ids []int, id int, open bool) bool {
	return errors.Is(Dispatch(ids, id, open), ErrNoParcel) == (open && FindParcel(ids, id) != nil)
}

func RuleHideMissing(err error) bool {
	return HideMissing(ErrNoParcel) == nil && (err == ErrNoParcel || errors.Is(HideMissing(err), ErrNoParcel) == errors.Is(err, ErrNoParcel))
}

func RuleHiddenNeverMissing(err error) bool {
	return !errors.Is(HideMissing(err), ErrNoParcel)
}

func RuleFirstFailure(errs []error, i int) bool {
	return i < 0 || i >= len(errs) || errs[i] == nil || FirstFailure(errs) != nil
}

func RuleLostInRange(attempts []Attempt) bool {
	n := Lost(attempts)
	return n >= 0 && n <= len(attempts)
}

func RuleLostSkipsDelivered(parcel int) bool {
	return Lost([]Attempt{{Parcel: parcel}, {parcel, ErrNoParcel}, {parcel, ErrDepotClosed}}) == 1
}

func RuleLabelMissing(name string) bool {
	return LabelMissing(fmt.Errorf("label %s: %w", name, fs.ErrNotExist)) && !LabelMissing(ErrNoParcel)
}
