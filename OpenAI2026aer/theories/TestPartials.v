(** OpenAI (2026), Lemma 2.5. Linearity and support
    of the coordinate derivatives of a smooth test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls HilbertFormCompactness
  TensorUP Hom FiniteCoordinates RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialArithmetic NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityOperations.
From CalderonZygmund1952 Require Import CompactPartial PartialProducts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestPartials.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Variables (f g u v : V -> R) (i : 'I_m).

(** Source for [aer_partial_zero]: blueprint eq:lt:gradient-equation.
    The zero test belongs to the domain of every coordinate derivative. *)
Lemma aer_partial_zero :
  smooth (fun _ => 0) /\ @cz_partial R m i (fun _ => 0) (fun _ => 0).
Proof.
have inside x (_ : setT x) : norm_domain_interior N setT x by exists 1; split=> //; exact: ltr01.
split.
- move=> k; exact (@norm_class_constant R V R^o N abs hN hR setT 0 k inside).
move=> x; exact (norm_differential_partial hN hR
  (@norm_differential_constant R V R^o N abs hN hR setT x 0 (inside x I)) i).
Qed.

(** Source for [aer_partial_add]: blueprint eq:lt:gradient-equation.
    Evaluate the sum of the differentials on the ith basis vector. *)
Lemma aer_partial_add :
  smooth f -> smooth g -> cz_partial i f u -> cz_partial i g v ->
  cz_partial i (fun x => f x + g x) (fun x => u x + v x).
Proof.
move=> sf sg du dv.
have [F df] := cz_smooth_derivative sf.
have [G dg] := cz_smooth_derivative sg.
rewrite -(cz_partial_value df du) -(cz_partial_value dg dv).
move=> x; exact (norm_differential_partial hN hR
  (norm_differential_add hR (df x) (dg x)) i).
Qed.

(** Source for [aer_partial_scale]: blueprint eq:lt:gradient-equation.
    Scalar multiplication commutes with the partial derivative. *)
Lemma aer_partial_scale (c : R) :
  smooth f -> cz_partial i f u ->
  cz_partial i (fun x => c * f x) (fun x => c * u x).
Proof.
move=> sf du; have [F df] := cz_smooth_derivative sf.
rewrite -(cz_partial_value df du).
move=> x; exact (norm_differential_partial hN hR
  (norm_differential_scale hN hR c (df x)) i).
Qed.

(** Source for [aer_partial_support]: blueprint eq:lt:gradient-equation.
    The specified partial derivative is the smooth one supported
    in the same closed ball. *)
Lemma aer_partial_support (s : R) :
  smooth f -> cz_supported s f -> cz_partial i f u -> smooth u /\ cz_supported s u.
Proof.
move=> sf off du.
have [p [sp op dp]] := cz_partial_exists i sf off.
have eq : u = p by apply: funext=> x; exact (norm_partial_derivative_unique hR (du x) (dp x)).
by rewrite eq.
Qed.
End TestPartials.
