(** Menne (2013), Theorem 3.2, p. 722. Subtract two corrected
    loads and retain the same small coefficient factor in the
    quadratic moment used for the Dirichlet iteration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm InnerProductUP InnerProductLaws Bilinear
  HilbertFormCompactness RealMetricBackground SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryFreezeDivergenceEquation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearIdentityFluxDifference.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set T.
Local Notation mu := (measure_restrict Leb U).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : T -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation flux := (@giusti_10_42_divergence_flux R m k).
Local Notation Sq f := (fun x : T => (NH (f x))^+2).

Lemma menne_3_2_coefficient_flux_sub (B : A) (v w : H) : flux B (v-w)=flux B v-flux B w.
Proof.
apply/subr0_eq; apply: (@inner_left_separates R H dot hH)=> z.
rewrite !(bilBl (inner_bilinear hH)) !giusti_10_42_divergence_flux_pairing.
by rewrite (bilBl (elliptic_form_symmetric_bilinear B).1) subrr.
Qed.

Theorem menne_3_2_corrected_load_difference_square (A0 : A) (a : X -> A) (F G g : X -> H) b delta :
  0 <= delta -> (forall x, U x -> (op (A0-a x)%R <= delta%:E)%E) ->
  (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
  M (fun x => F x-G x) -> Int (Sq (fun x => F x-G x)) b ->
  let load (W : X -> H) x := g x + flux (A0-a x) (W x) in
  M (fun x => load F x-load G x) /\ exists d : R,
    Int (Sq (fun x => load F x-load G x)) d /\ 0 <= d <= delta^+2*b.
Proof.
move=> hDelta hA hB hFG hSquare load.
have hCoeff := @giusti_10_42_frozen_difference_borel R n k a A0 hB.
have h := @giusti_10_42_divergence_flux_square_moment R m k U (fun x => A0-a x)
  (fun x => F x-G x) hCoeff delta b hDelta hA hFG hSquare.
have e : (fun x => load F x-load G x) = (fun x => flux (A0-a x) (F x-G x)).
  by apply: funext=> x; rewrite /load opprD addrACA addrN add0r menne_3_2_coefficient_flux_sub.
have eSq := congr1 (fun f : X -> H => Sq f) e.
rewrite e eSq.
exact h.
Qed.
End NearIdentityFluxDifference.
