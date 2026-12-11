(** Giusti (2003), Proposition 10.1 and (10.8).
    Compare the frozen and shifted forms on the actual support
    of the weak once-cutoff gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerMetric InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticSymbolOperator EllipticEnergyComparison
  RealMetricBackground BorelFunctionUP BorelFunctionBasic
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic PartialFunctionBasic
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundarySupportedCoefficientPair.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFrozenPerturbation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Variable A : X -> S_m H R^o 2.
Variable A0 : S_m H R^o 2.
Local Notation B F f g := (fun x => elliptic_form_value (F x) (f x) (g x)).
Local Notation CB A p q := (fun x : E => (elliptic_form_value (A x) p q : RT)).
Local Notation delta := (fun x => (A0-A x)%R).
Variable W : X -> H.
Variable w c M d p : R.
Hypotheses (hM : 0 <= M) (hD : 0 <= d)
  (hAB : forall z z', is_borel_function (CB A z z'))
  (hBound : forall x, W x <> 0 -> (op (A x) <= M%:E)%E)
  (hOsc : forall x, W x <> 0 -> (op (delta x) <= d%:E)%E).

Theorem giusti_10_1_weak_frozen_perturbation :
  MH W -> I (SqH W) w -> I (B (fun _ => A0) W W) p -> c*w <= p ->
  exists a, I (B A W W) a /\ (c-d)*w <= a.
Proof.
move=> hW hw hp hP.
have h0e := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (W x))) hw.
have h0 : 0 <= w by move: h0e; rewrite lee_fin.
have hDelta z z' : is_borel_function (CB delta z z').
  have hC : continuous (fun p : RT => (elliptic_form_value A0 z z'-p : RT)).
    change (continuous (fun p : R^o => (elliptic_form_value A0 z z'-p : R^o))).
    move=> z0; apply: cvgB; [exact: cvg_cst | exact: cvg_id].
  have h := borel_function_composition (hAB z z') (continuous_borel_function hC).
  have e : CB delta z z' = fun x : E => (elliptic_form_value A0 z z'-elliptic_form_value (A x) z z' : RT).
    by apply: funext=> x; rewrite elliptic_form_value_sub.
  by rewrite e.
have [r [hr hR]] := @giusti_10_1_supported_coefficient_pair_integral R m k U delta hDelta
  W W d w w hD hOsc hW hW hw hw.
have hrD := le_trans (ler_norm r) hR.
rewrite -mulrA -expr2 sqr_sqrtr // in hrD.
have [a [ha _]] := @giusti_10_1_supported_coefficient_pair_integral R m k U A hAB
  W W M w w hM hBound hW hW hw hw.
have hP' := real_total_integral_add hm ha hr.
have e : (fun x => B A W W x+B delta W W x) = B (fun _ => A0) W W.
  by apply: funext=> x; rewrite elliptic_form_value_sub addrC subrK.
rewrite e in hP'.
have eq := EFin_inj (measure_integral_unique hp hP').
exists a; split=> //.
rewrite mulrBl lerBlDr.
by apply: le_trans hP _; rewrite eq lerD2l.
Qed.
End BoundaryFrozenPerturbation.
