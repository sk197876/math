(** Giusti (2003), Lemma 8.1, p. 264. A smooth scalar field's
    difference quotient is the mean of the directional derivative
    on the corresponding line segment. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals.
From Federer Require Import Hom RealNormUP NormClassOneUP NormClassOneDirectionalField
  NormDifferentialUP NormDifferentialAffineLine NormHigherCurveDerivativeUP
  NormedCurveFundamentalTheorem ScalarNormalizationRegularity SegmentAverage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SegmentDifference.
Variables (R : realType) (X : lmodType R).
Variable NX : X -> R.
Hypothesis hNX : is_real_norm NX.
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Variable u : X -> R^o.
Variable D : X -> Hom X R^o.
Hypothesis hD : is_norm_class_one_field NX NS setT u D.

Theorem giusti_8_1_directional_segment_mean x v (t : R) : t != 0 ->
  t^-1 * (u (x+t*:v)-u x) = segment_average (fun s => D (x+s*:(t*:v)) v).
Proof.
move=> ht.
pose h := t*:v.
pose f s := u (x+s*:h).
pose g s := D (x+s*:h) h.
pose q s := D (x+s*:h) v.
have hLine s : has_norm_differential NS NS setT f s
    (@scalar_coefficient_linear_map R R^o (g s)).
  have hDer := @norm_class_one_differential R X R^o NX NS setT u D hD (x+s*:h) Logic.I.
  have hAff := @norm_differential_along_affine_line R X R^o NX NS hNX hNS
    setT u x h s (D (x+s*:h)) hDer.
  have eL : hom_comp (D (x+s*:h)) (@scalar_coefficient_linear_map R X h) =
      @scalar_coefficient_linear_map R R^o (g s).
    by apply: hom_ext=> a; rewrite hom_compE /scalar_coefficient_linear_map /= linearZ.
  by rewrite eL in hAff.
have hG : norm_class_zero NS NS setT g.
  have hC := @norm_class_one_directional_continuous R X R^o NX NS hNX hNS setT u D h hD.
  exact: (@norm_class_zero_along_affine_line R X R^o NX NS hNX setT _ x h hC).
have hQ : norm_class_zero NS NS setT q.
  have hC := @norm_class_one_directional_continuous R X R^o NX NS hNX hNS setT u D v hD.
  exact: (@norm_class_zero_along_affine_line R X R^o NX NS hNX setT _ x h hC).
have hFTC := @normed_curve_fundamental_theorem R R^o NS hNS setT f g 0 1
  (@ler01 R) (fun _ _ => Logic.I) (fun s _ => hLine s) hG.
have hReg : segment_regular g by exists setT; split=> //.
have hRegQ : segment_regular q by exists setT; split=> //.
have e := @segment_average_unique R g _ hReg hFTC.
have eScale : g = fun s => t*q s.
  apply: funext=> s.
  by rewrite /g /q /h [D _ (t*:v)]linearZ.
rewrite /f scale1r scale0r addr0 eScale (@segment_average_scale R t q hRegQ) in e.
by rewrite -/h -e mulrA mulVf ?mul1r.
Qed.
End SegmentDifference.
