(** Kolasiński, Lemmas 9.18 and 9.19.
    The lifted test uses the whole-domain derivative. Its
    restriction yields the same flux integral on the part of
    the sheet base inside the test ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  EuclideanLebesgueDimensions CurrentMapDifferential EllipticSystemForms EllipticTestExtension
  MeasureSubsetIntegral MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialZeroExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetFluxRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (U A : set X) (theta : R_n R m -> R_n R k) (Df : X -> H) (dG : H -> Hom H R^o).
Local Notation global := (@current_map_differential R m k setT theta).
Local Notation local := (@current_map_differential R m k U theta).

Theorem mk2_9_19_restrict_sheet_flux (v : R) :
  is_elliptic_system_test U theta ->
  is_measure_subset_integral Leb A (real_total_integrand (fun x => dG (Df x) (global x))) v%:E ->
  is_measure_subset_integral Leb (U `&` A) (real_total_integrand (fun x => dG (Df x) (local x))) v%:E.
Proof.
move=> test integral.
have [agree outside] := @elliptic_test_restricted_gradient R m k U theta test.
apply: (measure_integral_graph_equivalent _ integral)=> x z.
case: (pselect (A x))=> Ax.
- rewrite (partial_function_zero_extension_on _ _ _ Ax).
  case: (pselect (U x))=> Ux.
  + have both : (U `&` A) x := conj Ux Ax.
    by rewrite (partial_function_zero_extension_on _ _ _ both) !real_total_integrand_graph agree.
  have off : ~ (U `&` A) x by move=> [inside _].
  rewrite (partial_function_zero_extension_off _ _ _ off) real_total_integrand_graph (outside x Ux).
  by rewrite (linear0 (hom_as_linear (dG (Df x)))); split.
have off : ~ (U `&` A) x by move=> [_ inside].
by rewrite (partial_function_zero_extension_off _ _ _ Ax) (partial_function_zero_extension_off _ _ _ off).
Qed.

End DecaySheetFluxRestriction.
