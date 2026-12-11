(** Giusti (2003), section 10.2, (10.35).
    Under the normalization of the gradient, the pure volume
    datum acquires one factor of the dilation ratio. Both
    signed test integrals have the same volume factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerProductUP InnerMetric InnerNorm InnerNormInequalities Hom HilbertFormCompactness
  NormDifferentialUP SymmetricForms EllipticSystemForms EllipticTestExtension CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP Bilinear EllipticSymbolOperator.
From Giusti2003 Require Import BoundaryHomothetyTest.
From Giusti2003 Require Import InteriorHomothetyMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHomothetyVolumeEquation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variable t : R.
Hypothesis ht : 0 < t.
Local Notation tau := (fun x : E => (t*:x : E)).
Local Notation inv := (fun x : E => (t^-1*:x : E)).
Local Notation scale := ((t^+m)^-1).
Variable U : set E.
Local Notation P := (tau @^-1` U).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hP : forall x, P x -> norm_domain_interior NX P x).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation D W f := (@current_map_differential R m k W f).
Local Notation dotY := (@euclidean_inner_product R k).
Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_35_dilated_volume_equation (F : X -> H) (g : X -> Y) :
  (forall phi, is_elliptic_system_test U phi -> exists s : R,
    I U (fun x => a (F x) (D U phi x)) s /\ I U (fun x => dotY (g x) (phi x)) s) ->
  forall psi, is_elliptic_system_test P psi -> exists s : R,
    I P (fun x => a (F (tau x)) (D P psi x)) s /\ I P (fun x => dotY (t*:g (tau x)) (psi x)) s.
Proof.
move=> hW psi hPsi.
have htInv : 0 < t^-1 by rewrite invr_gt0.
have hInv : cancel tau inv by move=> x; rewrite scalerA mulVf ?gt_eqF // scale1r.
have hTau : cancel inv tau by move=> x; rewrite scalerA mulfV ?gt_eqF // scale1r.
have eU : inv @^-1` P=U.
  apply/seteqP; split=> x.
  - move=> hx; exact (eq_ind (tau (inv x)) U hx x (hTau x)).
  move=> hx; exact (eq_ind x U hx (tau (inv x)) (esym (hTau x))).
have hDom x (hx : (inv @^-1` P) x) : norm_domain_interior NX (inv @^-1` P) x.
  by rewrite eU in hx *; exact: @hU x hx.
have [hPhi hD] := @giusti_10_7_dilation_test R m k t^-1 htInv P psi hDom hPsi.
rewrite invrK eU in hPhi.
pose phi x := t*:psi (inv x).
change (is_elliptic_system_test U phi) in hPhi.
have [s [hs hV]] := hW phi hPhi.
have [hPhiD _] := @elliptic_test_restricted_gradient R m k U phi hPhi.
have [hPsiD _] := @elliptic_test_restricted_gradient R m k P psi hPsi.
exists (scale*s); split.
- have hCh := @giusti_10_35_dilated_signed_integral R n t ht U _ _ hs.
  apply: (@measure_integral_almost_equal R E (mu P) (hm P) _ _ _ hCh).
  apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
  have hxU : U (tau x) := hx.
  exists (a (F (tau x)) (D P psi x))%:E.
  rewrite !real_total_integrand_graph -(@hPhiD (tau x) hxU) -(@hPsiD x hx).
  have e := hD (tau x).
  rewrite invrK in e.
  change (D setT phi (tau x)=D setT psi (inv (tau x))) in e.
  by rewrite hInv in e; rewrite e.
have hCh := @giusti_10_35_dilated_signed_integral R n t ht U _ _ hV.
apply: (measure_integral_graph_equivalent _ hCh)=> x w.
by rewrite !real_total_integrand_graph /phi hInv
  (bilZr (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
Qed.
End InteriorHomothetyVolumeEquation.
