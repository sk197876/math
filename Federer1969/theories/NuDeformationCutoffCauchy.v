(** Federer (1969), 4.2.26, pp. 424, 427 and 431.
    The finite strict superlevel cuts of an integral
    approximating sequence are Cauchy in the compact
    positive-weight neighbourhood at common regular levels. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  CurrentSupportLinearUnion CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP CurrentSliceFlatLength
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentNegate
  IntegralCurrentInclusions IntegralCurrentMonotone
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel
  LebesgueScalarMeasure MeasureAlmostUP MeasureAlmostBasic
  FlatChainsModNuCongruence FlatChainsModNuSize
  FlatChainsModNuSlice FlatChainsModNuLocalisation FlatChainsModNuSublevelLevels
  FlatChainsModNuSublevelLimit FlatChainsModNuSublevelSplits
  NuDeformationCutoffGeometry NuDeformationCutoffIntegral
  NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCutoffCauchy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Variables nu m : nat.
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation repr := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation massBase := (@CurrentMass.value R h2 n m Full hFull).
Local Notation intIn J := (@is_integral_current_supported_in R h2 n Full
  hFull m J).
Local Notation IFIn J := (@is_integral_flat_current_supported_in R h2 n Full
  hFull m J).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation Cauchy J := (@nu_deformation_cauchy R h2 n Full hFull nu J m).
Variable K CC : Index.
Hypothesis hKC : forall x, car K x -> Int (car CC) x.
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation lip := hu.2.
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation uc := (@admissible_weight_continuous R n u hu).
Local Notation lc := (metric_local_lipschitz_continuous_whole
  (metric_lipschitz_is_local lip)).
Variable Y : nat -> C.
Hypothesis hY : forall i, intIn K (Y i).
Hypothesis hYsum : exists B : R, forall N,
  (\sum_(i<N) Fnu K (Y i.+1 - Y i) <= B%:E)%E.
Local Notation hN i := (integral_current_normal_supported (hY i)).1.
Local Notation hR i := (hN i).1.1.
Local Notation Hi i r :=
  (@nu_deformation_superlevel_cut R h2 n u hu m (Y i) (hR i) r).
Local Notation G r := (@nu_level_ge_index R n Full u lip K r).
Local Notation Lo T hT r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT
    (@current_slice_closed_sublevel R n Full u r)
    (@current_slice_closed_sublevel_measurable R h2 n Full hFull
      u lc m T hT r)).
(** Source for [ordinary_difference]: Federer 4.2.26, p. 431,
    subtract the ordinary integral approximants in the same compact. *)
Let ordinary_difference i := integral_current_add_supported (hY i.+1)
  (integral_current_negate_supported (hY i)).
Local Notation hD i := (integral_current_normal_supported
  (ordinary_difference i)).1.1.1.
Local Notation Gamma :=
  (@nu_sublevel_gamma R h2 n Full hFull nu u lip CC m Y (fun i => hD i)).

(** Source for [nu_deformation_sublevel_cut_series]:
    the finite series in the definition of Gamma gives
    a Cauchy sequence of sublevel restrictions by the
    restriction linearity, as on Federer p. 427. *)
Local Lemma nu_deformation_sublevel_cut_series r :
  Gamma r -> Cauchy CC (fun i => Lo (Y i) (hR i) r).
Proof.
move=> [B hB].
pose V i := Lo (Y i) (hR i) r.
have hV i : IFIn CC (V i).
  apply: rectifiable_current_is_integral_flat_supported.
  exact: (@nu_sublevel_rect R h2 n Full hFull u lip K CC hKC
    m Y hY (fun i => hR i) i r).1.
have hM i := rectifiable_current_finite_mass
  (integral_current_is_rectifiable_supported (hY i)).
have hLin i : Lo (Y i.+1 - Y i) (hD i) r = V i.+1 - V i.
  have e : Y i.+1 - Y i = (-1) *: Y i + Y i.+1 by rewrite scaleN1r addrC.
  have hDS : repr ((-1) *: Y i + Y i.+1) by rewrite -e; exact: (hD i).
  have hDM : (massBase ((-1) *: Y i + Y i.+1) < +oo)%E.
    rewrite -e.
    exact: rectifiable_current_finite_mass
      (integral_current_is_rectifiable_supported (ordinary_difference i)).
  have e1 := @nu_flat_sublevel_linear R h2 n Full hFull u lip m (-1)
    (Y i) (Y i.+1) (hR i) (hR i.+1) hDS r (hM i) (hM i.+1) hDM.
  have e2 := @nu_flat_sublevel_congr R h2 n Full hFull u lip m _ _
    (hD i) hDS r e.
  by rewrite e2 e1 scaleN1r addrC.
have hSum : exists b : R, forall N,
    (\sum_(i<N) Fnu CC (V i.+1 - V i) <= b%:E)%E.
  by exists B=> N; under eq_bigr do rewrite -hLin; exact: hB.
have [W [_ hW]] := @nu_flat_series_limit R h2 n Full hFull nu
  CC m V hV hSum.
exact: (@nu_deformation_flat_limit_cauchy R h2 n Full hFull nu CC m W V hW).
Qed.

(** Source for [nu_deformation_superlevel_cuts_cauchy]:
    the common regular levels in the argument of Federer
    4.2.26, pp. 427 and 431. Each finite strict superlevel
    cut is integral, and its Cauchy control transfers to a
    compact neighbourhood at a positive level by p. 424. *)
Lemma nu_deformation_superlevel_cuts_cauchy (d : R) :
  0 < d -> exists (r : R) (J : Index),
    0 < r /\ r < d /\
    (forall x, car J x -> car CC x /\ r / 2 <= u x) /\
    (forall i, intIn J (Hi i r)) /\ Cauchy J (fun i => Hi i r).
Proof.
move=> hd.
have hGa := @nu_sublevel_gamma_ae R h2 n Full hFull nu u lip K CC
  hKC m Y hY (fun i => hD i) 0 d hd hYsum.
have hGa' := (@measure_almost_everywhere_on_implication R R L1
  `]0,d[ Gamma).1 hGa.
have hNor := @nu_deformation_superlevel_cuts_normal R h2 n u hu
  m Y (fun i => hN i).
have hBoth := measure_almost_everywhere_and hL1 hGa' hNor.
have [r [hr hrd [hGam hNormal]]] := @admissible_ae_point_in_interval R _ d
  hBoth hd.
have hrIn : r \in `]0,d[ by rewrite in_itv /= hr hrd.
have hSub := nu_deformation_sublevel_cut_series (hGam hrIn).
have [J [b [hb [hGJ [hJ hDist]]]]] :=
  @nu_deformation_cutoff_compact_neighbourhood R n K CC hKC u lip r hr.
have hSpt i : spt (Hi i r) `<=` car (G r).
  move=> x hx; split.
    apply: (@rectifiable_current_support R h2 n m Full hFull K (Y i)
      (integral_current_is_rectifiable_supported (hY i))).
    exact: current_measurable_restriction_support_subset hx.
  exact: (@admissible_superlevel_support R h2 n m u hu (Y i) (hN i) r x hx).
have hI i : intIn J (Hi i r).
  apply: (@nu_deformation_normal_rectifiable_interior R h2 n m _ J (hNormal i)).
    apply: (@nu_deformation_superlevel_cut_rectifiable R h2 n u hu
      m (Y i) (hR i) r).
    exists K; exact: integral_current_is_rectifiable_supported (hY i).
  by move=> x hx; exact: hGJ x (hSpt i x hx).
have hKsub : car K `<=` car CC.
  by move=> x hx; exact (@norm_domain_interior_member R X NX hNX
    (car CC) x (@hKC x hx)).
have hYC i : IFIn CC (Y i).
  apply: (@integral_flat_current_compact_monotone R h2 n Full hFull
    K CC hKsub m).
  exact: rectifiable_current_is_integral_flat_supported
    (integral_current_is_rectifiable_supported (hY i)).
have hYCsum : exists B : R, forall N,
  (\sum_(i<N) Fnu CC (Y i.+1 - Y i) <= B%:E)%E.
  have [B hB] := hYsum; exists B=> N.
  apply: le_trans _ (hB N); apply: lee_sum=> i _.
  exact: nu_flat_size_mono hKsub.
have [W [_ hW]] := @nu_flat_series_limit R h2 n Full hFull nu
  CC m Y hYC hYCsum.
have hYc := @nu_deformation_flat_limit_cauchy R h2 n Full hFull
  nu CC m W Y hW.
have eHi i : Hi i r = Y i - Lo (Y i) (hR i) r.
  have e := @nu_flat_sublevel_pair R h2 n Full hFull u lip m (Y i) (hR i) r.
  rewrite /nu_deformation_superlevel_cut (Prop_irrelevance uc lc).
  by apply/eqP; rewrite eq_sym subr_eq addrC -e.
have hHiC : Cauchy CC (fun i => Hi i r).
  have e : (fun i => Hi i r) = (fun i => Y i - Lo (Y i) (hR i) r).
    exact: funext eHi.
  rewrite e; exact: nu_deformation_cauchy_subtract hYc hSub.
exists r, J; split=> //; split=> //; split=> //; split=> //.
move=> e he.
pose c := 1 + b^-1.
have hc : 0 < c by rewrite /c ltr_wpDr ?ltr01 ?invr_ge0 ?ltW.
have heta : 0 < (e / 2) / c by rewrite !divr_gt0 ?ltr0n.
have [N hSmall] := hHiC _ heta.
exists N=> i j hi hj.
pose D := Hi i r - Hi j r.
have hDInt : intIn J D.
  exact: integral_current_add_supported (hI i)
    (integral_current_negate_supported (hI j)).
have hJsub : car J `<=` car CC by move=> x hx; exact: (hJ x hx).1.
have hDFlat : IFIn CC D.
  apply: (@integral_flat_current_compact_monotone R h2 n Full hFull
    J CC hJsub m).
  exact: rectifiable_current_is_integral_flat_supported
    (integral_current_is_rectifiable_supported hDInt).
have hDS : spt D `<=` car (G r).
  move=> x hx.
  have ee : D = (-1) *: Hi j r + Hi i r by rewrite /D scaleN1r addrC.
  rewrite ee in hx.
  case: (@current_support_linear_union R h2 n m Full hFull
    (-1) (Hi j r) (Hi i r) x hx); exact: hSpt.
have hBound := @federer_4_2_26_localisation_bound R h2 n Full hFull nu
  (G r) J CC m D b hDFlat hDS hGJ hb (fun x y _ => hDist x y).
apply: le_lt_trans hBound _.
have hUp : (Fnu CC D <= (((e / 2) / c)%:E))%E := ltW (hSmall i j hi hj).
apply: le_lt_trans (lee_wpmul2l _ hUp) _.
  by rewrite lee_fin; exact: ltW hc.
rewrite -EFinM lte_fin [c * _]mulrC divfK ?gt_eqF //.
by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
Qed.
End NuDeformationCutoffCauchy.
