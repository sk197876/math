(** Federer (1969), 4.2.26, p. 430. A top-dimensional
    representative modulo positive nu has its ordinary mass.
    Use the actual approximants of the mod-nu mass and size,
    then minimize the scalar integrand under integer shifts. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal lra.
From Federer Require Import Hom ExtendedRealOrderTopology
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentVariationSubadditive
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions EuclideanLebesgueDimensions
  EuclideanCompactLebesgueData EuclideanHausdorffLebesgue MeasureUP
  SummableRealFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  NormalTopCoefficient SubgraphMeasurableTopVariation
  FlatChainsModNuSize FlatChainsModNuMass FlatChainsModNuMassApprox
  NuRepresentativeDefinition NuRepresentativeDensityBound
  NuRepresentativeBalance
  NuRepresentativeTopDensity NuRepresentativeTopApproximation
  NuRepresentativeTopComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeTopMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation Mt := (@CurrentMass.value R h2 n n setT hV).
Local Notation Mnu := (@nu_mass R h2 n setT hV nu n).
Local Notation Fnu K := (@nu_flat_size R h2 n setT hV K nu n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNZ).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation rep := (@nu_representative R h2 n setT hV nu n).
Local Notation scalar := (@nu_top_integer_scalar_action R h2 n).
Local Notation cap := ((nu%:R : R) / 2).

(** Source for [nu_representative_top_scalar_bound]: the
    representative variation bound of Federer 4.2.26, p. 430,
    gives the stated scalar bound on the same initial top density.
    H^n is L^n by 2.10.35, including the zero-dimensional case. *)
Lemma nu_representative_top_scalar_bound (T : C) : rep T ->
  exists f : Z -> R,
    scalar T f /\
    measure_almost_everywhere Leb [set x | `|f x| <= cap].
Proof.
move=> hRep.
have [f [K [hAction hOff]]] := @nu_top_integer_density R h2 n T hRep.1.
exists f; split; first exact: hAction.
have [hf hT _] := hAction.
have [hRepr eMeasure] :=
  @subgraph_measurable_top_variation R h2 n f T hf hT.
pose k := fun x : Z => `|f x|.
have hNormOff x : ~ smooth_compact_carrier K x -> k x = 0.
  by move=> hx; rewrite /k (hOff x hx) normr0.
have hCap : 0 <= cap by rewrite divr_ge0.
have hBound (A : set XT) :
    (measure_with_density Leb (real_total_integrand k) A <=
      cap%:E * Leb A)%E.
  have h := @nu_representative_bound R h2 n setT hV nu n T hRep hRepr A.
  by rewrite eMeasure (@euclidean_hausdorff_spherical_lebesgue R n A).1 in h.
exact: (@nu_density_bound_from_measure R Z Leb hm k cap
  (smooth_compact_carrier K)
  (@euclidean_smooth_compact_lebesgue_finite R n setT K)
  hNormOff hCap (fun x => normr_ge0 (f x)) hBound).
Qed.

(** Source for [federer_4_2_26_representative_top_mass]: "M^nu(T) =
    M(T)" in the top-dimensional case of a representative mod nu,
    Federer 4.2.26, p. 430. The scalar comparison holds even if the
    correction is unbounded, and the original size and mass are
    used in all approximation steps. *)
Theorem federer_4_2_26_representative_top_mass (T : C) :
  (0 < nu)%N -> rep T -> Mnu T = Mt T.
Proof.
move=> hNu hRep.
have [K hK] := hRep.1.
have hUpper := @nu_mass_le_rect_mass R h2 n setT hV nu K n T hK.
have hIF : @is_integral_flat_current R h2 n setT hV n T.
  exists K; exact: rectifiable_current_is_integral_flat_supported hK.
have hLeast := (@federer_4_2_26_mass_least R h2 n setT hV nu n T hIF).1.
have [f [hAction hfSmall]] := nu_representative_top_scalar_bound hRep.
have [hf hT _] := hAction.
apply/eqP; rewrite eq_le hUpper /=.
apply/lee_addgt0Pr=> e he.
pose eta := e / 3.
have hEta : 0 < eta by rewrite /eta divr_gt0.
have [L [R0 [_ [hFlat hMassR]]]] := hLeast eta hEta.
have hFin : (Fnu L (T - R0) < +oo)%E := le_lt_trans hFlat (ltry eta).
have [A [Q [_ hQ eCorrection hA]]] :=
  @nu_top_flat_correction R h2 n setT hV L nu (T - R0) eta hFin hEta.
have hRectQ : @is_rectifiable_current R h2 n setT hV n Q by exists L.
have [q [_ [hScalarQ _]]] := @nu_top_integer_density R h2 n Q hRectQ.
have eResidual : T - Q *+ nu = R0 + A.
  have eT : T = (T - R0) + R0 by rewrite subrK.
  rewrite eT eCorrection addrAC addrK.
  exact: addrC.
have [hq hQAction hIntQ] := hScalarQ.
have hPoint : measure_almost_everywhere Leb
    [set x | `|f x| <= `|f x - (nu%:R : R) * q x|].
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_and hm hfSmall hIntQ))=> x [hx [j hj]].
  change (is_true (`|f x| <= `|f x - (nu%:R : R) * q x|)).
  rewrite hj.
  exact: (@nu_balanced_real_coefficient_minimal R nu hNu (f x) j hx).
have hMin := @nu_top_residual_mass_comparison R h2 n nu T Q f q
  hf hT hq hQAction hPoint.
apply: le_trans hMin _.
rewrite eResidual.
apply: le_trans (current_mass_subadditive R0 A) _.
have hA' := le_trans (ltW hA) (leeD hFlat (lexx eta%:E)).
apply: le_trans (leeD hMassR hA') _.
rewrite -addeA -!EFinD.
have eEta : eta + (eta + eta) = e by rewrite /eta; lra.
by rewrite eEta.
Qed.
End NuRepresentativeTopMass.
