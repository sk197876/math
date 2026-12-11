(** Federer (1969), 4.2.2, p. 397: the restrictions T restricted to
    U_r = {x : u(x) > r} of a normal current T in R^n, for the
    Lipschitzian weight u >= 0.  We prove that they are flat with finite
    mass, that spt(T restricted to U_r) is contained in {u >= r}, the
    identity T restricted to U_s minus T restricted to U_r equals T
    restricted to {s < u <= r} for s <= r, and that T restricted to U_r
    is normal for L^1 almost all r, by the slices of 4.2.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity NormOpenDomainLaws SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  NormalCurrentsUP FlatCurrentsUP IntegralCurrentInclusions
  CurrentSupportGeometry CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionIntersection
  CurrentMeasurableRestrictionWhole CurrentSlicesUP CurrentSliceNormal
  CurrentSliceFlatLength DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  EuclideanLebesgueBoxes NormalCurrentBoundary CurrentFiniteMassTriangle
  AdmissibleDeformationUP AdmissibleDeformationLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [admissible_ae_point_in_interval]: a property holding for
    L^1 almost all r holds for some r in every interval (0, d), d > 0;
    used to choose the radii r of Federer 4.2.2, pp. 397-398. *)
Lemma admissible_ae_point_in_interval (R : realType) (P : set R) (d : R) :
  measure_almost_everywhere (@lebesgue_scalar_measure R) P -> 0 < d ->
  exists r : R, [/\ 0 < r, r < d & P r].
Proof.
move=> hP hd; apply: contrapT=> hNo.
have hL := lebesgue_scalar_is_measure R.
have hSub : `]0, d[ `<=` ~` P.
  move=> r; rewrite /= in_itv /= => /andP [h0 h1] hr.
  by apply: hNo; exists r.
have hNull := @measure_null_subset R (real_line_metric R) _ hL _ _ hSub hP.
have hLen := @lebesgue_scalar_open_interval R 0 d (ltW hd).
rewrite hNull subr0 in hLen.
by move: hd; rewrite lt_neqAle=> /andP [/eqP hne _]; apply: hne; case: hLen.
Qed.

Section AdmissibleDeformationSuperlevel.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation M := (fun p => @CurrentMass.value R h2 n p Full hFull).
Local Notation spt :=
  (fun p (P : C p) => @current_support R h2 n Full hFull p P).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Variable T : C m.
Hypothesis hN : @is_normal_current R h2 n Full hFull m T.
Local Notation hT := hN.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation hUr r :=
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T hT r).
Local Notation Tr r :=
  (@current_measurable_restriction R h2 n m Full hFull T hT (U r) (hUr r)).

(** Source for [admissible_superlevel_support]: spt(T restricted to
    U_r) is contained in {x : u(x) >= r}, Federer 4.2.2, p. 397, by the
    restriction of 4.1.7, p. 356. *)
Lemma admissible_superlevel_support r : spt m (Tr r) `<=` [set x | r <= u x].
Proof.
move=> x hx; rewrite /=; case: (leP r (u x))=> // hlt.
exfalso; apply: hx.2.
exists [set y | u y < r]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hc _ (@open_lt R r)).
- move=> phi hPhi.
  apply: current_measurable_restriction_test_outside=> z hz.
  have hLower : u (set_val z) < r := hPhi _ hz.
  move=> hgt; have := lt_trans hLower hgt; by rewrite ltxx.
Qed.

(** Source for [admissible_superlevel_domain]: for r > 0 the support
    of T restricted to U_r lies in the domain {u > 0} of a u admissible
    function, Federer 4.2.2, p. 397. *)
Lemma admissible_superlevel_domain r :
  0 < r -> spt m (Tr r) `<=` admissible_domain u.
Proof.
by move=> hr x /admissible_superlevel_support hx; apply: lt_le_trans hr hx.
Qed.

(** Source for [admissible_restriction_flat_mass]: for every
    ||T|| measurable A, T restricted to A is flat and
    M(T restricted to A) = ||T||(A) <= M(T) < oo, Federer 4.1.7,
    p. 356, used in 4.2.2, p. 397. *)
Lemma admissible_restriction_flat_mass (A : set UT)
    (hA : measure_measurable mu A) :
  @is_flat_current R h2 n m Full hFull
    (@current_measurable_restriction R h2 n m Full hFull T hT A hA) /\
  (M m (@current_measurable_restriction R h2 n m Full hFull T hT A hA)
    < +oo)%E.
Proof.
have [[K hK] hMass] := normal_current_flat_finite_mass hN.
split.
  exists K.
  exact: (@flat_summable_measurable_restriction_supported R h2 n m Full hFull K
    T hT hMass hK A hA).
rewrite (@current_measurable_restriction_mass R h2 n m Full hFull T hT A hA).
apply: le_lt_trans hMass.
rewrite (current_represented_mass_total hT).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
exact: (@measure_mono R UT mu hm A setT (@subsetT _ A)).
Qed.

(** Source for [admissible_superlevel_difference]: for s <= r,
    T restricted to U_s minus T restricted to U_r is T restricted to
    {s < u <= r}, Federer 4.2.2, p. 397 (the identity
    f#(T restricted to U_s) - f#(T restricted to U_r) =
    f#[T restricted to (U_s - U_r)]). *)
Lemma admissible_superlevel_difference s r (hsr : s <= r)
    (hB : measure_measurable mu (U s `&` ~` U r)) :
  Tr s - Tr r =
    @current_measurable_restriction R h2 n m Full hFull T hT
      (U s `&` ~` U r) hB.
Proof.
have hS := @current_measurable_restriction_representable R h2 n m Full hFull
  T hT (U s) (hUr s).
pose nu := @NormalisedCurrent.measure R h2 n m Full hFull (Tr s) hS.
have hA1 : measure_measurable nu (U r).
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT (U s) (hUr s) hS (U r) (hUr r)).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
have hCr : measure_measurable mu (~` U r).
  exact: measure_measurable_complement (hUr r).
have hA2 : measure_measurable nu (~` U r).
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT (U s) (hUr s) hS (~` U r) hCr).
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull (Tr s) hS (U r) (~` U r) hA1 hA2
  (fun x => conj (fun h hn => hn h) (@contrapT _)).
have hSet : U s `&` U r = U r.
  apply/seteqP; split=> x; first by case.
  by move=> hx; split=> //; apply: le_lt_trans hsr hx.
have hI1 : measure_measurable mu (U s `&` U r) by rewrite hSet; exact: (hUr r).
have hE1 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hT (U s) (hUr s) hS (U r) (hUr r) hA1 hI1.
have hE2 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hT (U s) (hUr s) hS (~` U r) hCr hA2 hB.
have hE3 := @current_measurable_restriction_set_congruence R h2 n m Full hFull
  T hT _ _ hI1 (hUr r) hSet.
rewrite {1}hPair hE1 hE2 hE3.
by rewrite addrC addKr.
Qed.
End AdmissibleDeformationSuperlevel.

Section AdmissibleDeformationSuperlevelNormal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation M := (fun p => @CurrentMass.value R h2 n p Full hFull).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Local Notation hc := (@admissible_weight_continuous R n u hu).
Local Notation U r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Tr m T hN r :=
  (@current_measurable_restriction R h2 n m Full hFull T hN.1.1 (U r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc m T
      hN.1.1 r)).

(** Source for [admissible_superlevel_compact_support]: T restricted to
    U_r has compact support, since spt T is compact, Federer 4.1.7,
    p. 358, used in 4.2.2, p. 397. *)
Lemma admissible_superlevel_compact_support m (T : C m)
    (hN : @is_normal_current R h2 n Full hFull m T) r :
  compact [set x : real_norm_metric_space hNX |
    @current_support R h2 n Full hFull m (Tr m T hN r) x].
Proof.
pose K := @Build_smooth_compact_set R X NX hNX Full
  (@current_support R h2 n Full hFull m T) (fun _ _ => I) hN.2.
apply: (@current_support_compact_bound R h2 n m Full hFull K).
exact: current_measurable_restriction_support_subset.
Qed.

(** Source for [admissible_superlevel_normal_zero]: in degree zero
    T restricted to U_r is normal for every r, Federer 4.2.2, p. 397. *)
Lemma admissible_superlevel_normal_zero (T : C 0%N)
    (hN : @is_normal_current R h2 n Full hFull 0%N T) r :
  @is_normal_current R h2 n Full hFull 0%N (Tr 0%N T hN r).
Proof.
split; last exact: admissible_superlevel_compact_support.
split=> //; exact: current_measurable_restriction_representable.
Qed.

(** Source for [admissible_superlevel_normal_slice]: in positive degree
    T restricted to U_r is normal whenever M<T,u,r+> < oo, since
    d(T restricted to U_r) = (dT) restricted to U_r - <T,u,r+>, Federer
    4.2.1, p. 395, used in 4.2.2, p. 398. *)
Lemma admissible_superlevel_normal_slice j (T : C j.+1)
    (hN : @is_normal_current R h2 n Full hFull j.+1 T) r :
  (M j (@current_slice_plus R h2 n j Full hFull u hc T hN.1.1 hN.1.2 r)
    < +oo)%E ->
  @is_normal_current R h2 n Full hFull j.+1 (Tr j.+1 T hN r).
Proof.
move=> hSlice.
split; last exact: admissible_superlevel_compact_support.
split; first exact: current_measurable_restriction_representable.
rewrite /has_representable_current_boundary.
apply: current_finite_mass_representation.
pose B := @current_boundary R h2 n j Full hFull T.
have hNB : @is_normal_current R h2 n Full hFull j B.
  exact: normal_current_boundary hN.
have hBT : hNB.1.1 = hN.1.2 := Prop_irrelevance _ _.
have [_ hBMass] := admissible_restriction_flat_mass (hN:=hNB)
  (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
    B hNB.1.1 r).
have hEq : @current_boundary R h2 n j Full hFull (Tr j.+1 T hN r) =
    @current_measurable_restriction R h2 n j Full hFull B hNB.1.1 (U r)
      (@current_slice_strict_superlevel_measurable R h2 n Full hFull u hc j
        B hNB.1.1 r) -
    @current_slice_plus R h2 n j Full hFull u hc T hN.1.1 hN.1.2 r.
  rewrite /current_slice_plus opprB addrC.
  have hP : hNB.1.1 = hN.1.2 := Prop_irrelevance _ _.
  rewrite /B; move: (hNB.1.1) hP=> hB0 ->.
  by rewrite subrK.
rewrite hEq.
apply: le_lt_trans (admissible_mass_triangle _ _) _.
rewrite current_mass_negate.
by rewrite lte_add_pinfty.
Qed.

(** Source for [admissible_superlevel_normal_ae]: T restricted to U_r
    is normal for L^1 almost all r, by 4.2.1, p. 396, used in Federer
    4.2.2, pp. 397-398. *)
Lemma admissible_superlevel_normal_ae m (T : C m)
    (hN : @is_normal_current R h2 n Full hFull m T) :
  measure_almost_everywhere (@lebesgue_scalar_measure R)
    [set r | @is_normal_current R h2 n Full hFull m (Tr m T hN r)].
Proof.
have hL := lebesgue_scalar_is_measure R.
case: m T hN=> [|j] T hN.
  apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL setT)
    (measure_almost_everywhere_true hL)=> r _.
  exact: admissible_superlevel_normal_zero.
have hFinite := @current_slice_plus_mass_finite_ae R h2 n j Full hFull u hu.2
  T hN.
apply: (@measure_almost_everywhere_mono R (real_line_metric R) _ hL _ _ _
  hFinite)=> r hr.
apply: admissible_superlevel_normal_slice.
by rewrite (Prop_irrelevance hc
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hu.2))).
Qed.
End AdmissibleDeformationSuperlevelNormal.
