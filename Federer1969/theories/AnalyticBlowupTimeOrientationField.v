(** Federer (1969), 4.3.18, p. 459. The unit field of the
    positive-time block cut determines the spatial coefficient of
    each slice. The normalized spatial field is unchanged by
    positive dilation, by 4.1.31(2), p. 390. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity FiniteIndependence EuclideanScalarCoordinateMaps EuclideanBlockLinearMaps
  GradedComponents ExteriorGrading ExteriorHomogeneousProducts ExteriorNorm ExteriorNormNaturality
  ExteriorMaps AlternatingForms LeftInterior OneFormIdentification
  CurrentCoefficientNorms CurrentRectifiableFieldUP
  AnalyticChainOrientationAlgebra AnalyticCurrentBlowupMaps AnalyticCurrentBlowupDifferential
  AnalyticCurrentBlowupPresentation AnalyticBlowupTimeOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeOrientationField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Hypotheses (hmn : (m<=n)%N) (hdm : (m.+1<=1+n)%N).
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation EN i := (exterior_norm h2 (@euclidean_inner_productP R i)).
Local Notation I := (hom_as_linear (@euclidean_last_injection_map R 1 n)).
Local Notation a := (@euclidean_scalar_coordinate_map R d (lshift n (@ord0 0))).
Local Notation E v := (exterior_reindex (addnK 1 m) (left_interior h2 (leq_addl m 1) v (one_form a))).
Local Notation Re v := (exterior_reindex (esym (addn1 m)) v).
Local Notation p := (@analytic_blowup_time R n).
Local Notation h := (@analytic_blowup_product R n).
Local Notation Dh := (@analytic_blowup_differential R n).
Local Notation σ := ((-1:R)^+(n-m)%N).
Variable B : set (T n).
Local Notation A := [set w : T d | 0 < p w /\ B (h w)].
Variable O : set (T d).
Local Notation AO := [set w : T d | A w /\ O w].
Variable D0 : X n -> 'I_(n-m) -> Hom (X n) R^o.
Local Definition time_orientation_differential (w : X d) (i : 'I_(d-m.+1)) :=
  hom_comp (D0 (h w) (cast_ord (@analytic_blowup_codimension n m) i)) (Dh w).
Local Notation D := time_orientation_differential.
Hypothesis hD0 : forall x, B x -> finite_independent (D0 x).
Hypothesis hD : forall w, A w -> finite_independent (D w).
Variable xi0 : X d -> exterior_power (X d) m.+1.
Hypotheses
  (hXiOn : forall w, AO w -> xi0 w =
    σ *: @analytic_block_zeta R h2 d m.+1 hdm (D w))
  (hXiOff : forall w, ~AO w -> xi0 w=0).
Local Notation xi w := (Re (xi0 w)).

(** Source for [analytic_blowup_spatial_coefficient]: the oriented
    spatial coefficient in the time-slice computation of Federer
    4.3.18, p. 459, extended by zero off the cut. *)
Definition analytic_blowup_spatial_coefficient w : exterior_power (X n) m :=
  if pselect (AO w) then @analytic_block_zeta R h2 n m hmn (D0 (h w)) else 0.
Local Notation psi := analytic_blowup_spatial_coefficient.

Lemma analytic_blowup_cut_field_unit w : AO w -> EN d (xi0 w) = 1.
Proof.
move=> hw; rewrite (@hXiOn w hw) exterior_norm_scale normr_sign.
by rewrite (@analytic_block_zeta_unit R h2 d m.+1 hdm (D w) (@hD w hw.1)) mul1r.
Qed.

(** Source for [analytic_blowup_cut_field_locus]: the fibre
    calculation in Federer 4.3.18, p. 459, concerns precisely the
    points of the oriented cut. *)
Lemma analytic_blowup_cut_field_locus :
  current_rectifiable_field_locus (fun w => xi w) = AO.
Proof.
apply/seteqP; split=> w.
- move=> /eqP hNe; apply: contrapT=> hOff; apply: hNe.
  by rewrite (@hXiOff w hOff) linear0.
- move=> hw; apply/eqP=> he.
  have hUnit := analytic_blowup_cut_field_unit hw.
  have eN : EN d (xi w) = 1 by rewrite exterior_norm_reindex.
  by move: eN; rewrite he exterior_norm_zero; move=> /eqP; rewrite eq_sym oner_eq0.
Qed.

(** Source for [analytic_blowup_cut_field_contraction]: the
    time contraction of the oriented compact cut, p. 459. *)
Theorem analytic_blowup_cut_field_contraction w :
  current_rectifiable_field_locus (fun w => xi w) w ->
  EN d (xi w) = 1 /\ EN n (psi w) = 1 /\
  exists c : R, 0<c /\ E (xi w)=c *: exterior_power_map I m (psi w).
Proof.
rewrite analytic_blowup_cut_field_locus=> hw.
have hU := analytic_blowup_cut_field_unit hw.
split; first by rewrite exterior_norm_reindex.
rewrite /psi; case: (pselect (AO w))=> hA; last by case: (hA hw).
have hI0 := @hD0 (h w) hw.1.2.
split; first exact: (@analytic_block_zeta_unit R h2 n m hmn (D0 (h w)) hI0).
have eE v : E (Re v) = @analytic_blowup_time_contraction R h2 n m v.
  apply: val_inj.
  change (component_val (E (Re v)) = component_val (@analytic_blowup_time_contraction R h2 n m v)).
  by rewrite /analytic_blowup_time_contraction !exterior_reindexE !left_interiorE ?exterior_reindexE.
rewrite eE (@hXiOn w hw).
exact: (@analytic_blowup_time_oriented_contraction R h2 n m hmn hdm w (D0 (h w))
  hw.1.1 hI0 (@hD w hw.1)).
Qed.

Lemma analytic_blowup_cut_field_coefficient_off w :
  ~ current_rectifiable_field_locus (fun w => xi w) w -> psi w=0.
Proof.
rewrite analytic_blowup_cut_field_locus /psi; by case: pselect.
Qed.
End AnalyticBlowupTimeOrientationField.
