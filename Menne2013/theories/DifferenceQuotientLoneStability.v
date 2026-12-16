(** Menne (2013), Lemma 3.6, p. 725. For a fixed increment the
    integral of the actual difference quotient is stable under
    local L1 approximation. Both errors lie in translated
    restrictions of the original ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerProductUP InnerNorm InnerNormDifferential InnerNormInequalities InnerMetric HilbertFormCompactness
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialExtendedOrderLoci RadialHolderExtensionPolar
  SummableRealFunctionUP SummableRealArithmetic.
From Giusti2003 Require Import BoundaryTranslationPatch BoundaryScalarMeasurePullback.
From Menne2013 Require Import InteriorLoneRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DifferenceQuotientLoneStability.
Variables (R : realType) (m : nat) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hV : is_inner_product dot.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hV).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).

Lemma menne_3_6_length_integral_comparison (W : set T) (u v : X -> V) a b e :
  I W (fun x => N (u x)) a -> I W (fun x => N (v x)) b ->
  I W (fun x => N (u x-v x)) e -> a <= b+e.
Proof.
move=> hu hv he.
have hAdd := @real_total_integral_add R T (mu W) (hm W) _ _ _ _ hv he.
have hLe : measure_almost_everywhere (mu W)
  (partial_extended_le_locus (real_total_integrand (fun x => N (u x)))
    (real_total_integrand (fun x => N (v x)+N (u x-v x)))).
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (measure_almost_everywhere_true (hm W)))=> x _.
  exists (N (u x))%:E,(N (v x)+N (u x-v x))%:E.
  rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
  rewrite addrC; have h := @inner_norm_triangle R V dot hV (u x-v x) (v x).
  by rewrite subrK in h.
have h := @measure_integral_monotone R T (mu W) (hm W) _ _ _ _ hu hAdd hLe.
by move: h; rewrite lee_fin.
Qed.

Lemma menne_3_6_shifted_lone_restriction (W U : set T) (z : X) (f : X -> R) b :
  measure_measurable Leb W -> (forall x, W x -> U (x+z)) ->
  (forall x, 0 <= f x) -> I U f b ->
  exists c, I W (fun x => f (x+z)) c /\ 0 <= c <= b.
Proof.
move=> hW hSub hf hb.
pose tau (x : T) : T := z+x.
pose P := tau @` W.
have hPU : P `<=` U by move=> y [x hx <-]; rewrite /tau addrC; exact: hSub.
have hPM := @giusti_10_1_translation_patch_measurable R m z W hW.
have [c [hc hB]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb U P f b hPU hPM hf hb.
have hPush := @giusti_10_1_translation_patch_pushforward R m z W.
have h := @giusti_8_5_scalar_measure_pullback_integral R T T tau (mu W) (mu P)
  (hm W) (addrI z) hPush f _ hc.
have e : (fun x : T => f (tau x)) = (fun x : T => f (x+z)).
  by apply: funext=> x; rewrite /tau addrC.
by rewrite e in h; exists c.
Qed.

Theorem menne_3_6_quotient_lone_stability (W U : set T) (z : X) (u v : X -> V) h a b e :
  0 < h -> measure_measurable Leb W -> W `<=` U ->
  (forall x, W x -> U (x+z)) ->
  I W (fun x => N (h^-1*:(u (x+z)-u x))) a ->
  I W (fun x => N (h^-1*:(v (x+z)-v x))) b ->
  I U (fun x => N (v x-u x)) e ->
  a <= b+2*h^-1*e.
Proof.
move=> hh hW hSub hShift ha hb he.
pose err x := N (v x-u x).
have hN x : 0 <= err x := inner_norm_nonnegative hV _.
have [d [hd /andP[_ hdB]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb U W err e hSub hW hN he.
have [c [hc /andP[_ hcB]]] := menne_3_6_shifted_lone_restriction hW hShift hN he.
have hAdd := @real_total_integral_add R T (mu W) (hm W) _ _ _ _ hb
  (@real_total_integral_scale R T (mu W) (hm W) _ _ h^-1
    (@real_total_integral_add R T (mu W) (hm W) _ _ _ _ hc hd)).
have hInv : 0 <= h^-1 by rewrite invr_ge0 (ltW hh).
have hLe : forall x : T, N (h^-1*:(u (x+z)-u x)) <=
    N (h^-1*:(v (x+z)-v x))+h^-1*(err (x+z)+err x).
  move=> x.
  have eU : u (x+z)-u x = (v (x+z)-v x)+((u (x+z)-v (x+z))+(v x-u x)).
    by rewrite addrACA [v (x+z)+(u (x+z)-v (x+z))]addrC subrK
      [(-v x)+(v x-u x)]addrA addNr add0r.
  rewrite {1}eU scalerDr.
  apply: le_trans (inner_norm_triangle hV _ _) _.
  apply: lerD; first exact: lexx.
  rewrite inner_normZ (ger0_norm hInv).
  apply: (ler_wpM2l hInv).
  apply: le_trans (inner_norm_triangle hV _ _) _.
  by rewrite /err -[u (x+z)-v (x+z)]opprB inner_normN.
have hOrd : measure_almost_everywhere (mu W)
    (partial_extended_le_locus (real_total_integrand (fun x => N (h^-1*:(u (x+z)-u x))))
      (real_total_integrand (fun x => N (h^-1*:(v (x+z)-v x))+h^-1*(err (x+z)+err x)))).
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (measure_almost_everywhere_true (hm W)))=> x _.
  exists (N (h^-1*:(u (x+z)-u x)))%:E,
    (N (h^-1*:(v (x+z)-v x))+h^-1*(err (x+z)+err x))%:E.
  by rewrite !real_total_integrand_graph lee_fin.
have hl := @measure_integral_monotone R T (mu W) (hm W) _ _ _ _ ha hAdd hOrd.
move: hl; rewrite lee_fin=> hl.
apply: le_trans hl _.
have hB := ler_wpM2l hInv (lerD hcB hdB).
have eB : h^-1*(e+e) = 2*h^-1*e by ring.
by rewrite eB in hB; apply: lerD; first exact: lexx.
Qed.
End DifferenceQuotientLoneStability.
