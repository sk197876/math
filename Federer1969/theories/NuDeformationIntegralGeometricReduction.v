(** Federer (1969), 4.2.26, p. 431, (4.2.14)^nu. The finite Radon
    variation reduces the statement to compact projection-null sets.
    Then the integral-flat decomposition of 4.1.24, p. 381, reduces
    to the boundary of a rectifiable current in lower ambient degree.
    This is the modular form of the reductions in 4.2.14, p. 411. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric InnerOwnNormTopology CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySquared CurrentAboveDimension
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentBasic
  IsotropyGroupTopology TopologicalBorel ContinuousBorelPreimages
  MeasureUP MeasureBasic MeasureAlmostBasic BorelRegularMeasureUP
  RadonBorelRegularity RadonFiniteInnerRegularity IntegralGeometricMeasure
  FlatChainsModNuSplit FlatChainsModNuMass FlatChainsModNuMassApprox
  NuDeformationMassZero
  NuDeformationIntegralGeometricRectifiable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricOuterReduction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation flatMod d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation VV d := (@nu_variation R h2 n Full hFull nu d).
Local Notation pre E := ([set x : UT | E (set_val x)]).
Local Notation IG d hmn := (@integral_geometric_measure R n d hmn 1%E).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).

(** Source for [nu_deformation_integral_geometric_reduce_compact]:
    reduce arbitrary null sets to compact ones as in Federer 4.2.14,
    p. 411. Borel regularity of the integral-geometric measure and
    inner regularity of the actual finite modular variation in
    4.2.26, p. 427, give the reduction for the theorem on p. 431. *)
Lemma nu_deformation_integral_geometric_reduce_compact m
    (T : C m) (hmn : (m <= n)%N) (E : set X) :
  flatMod m T -> (Mnu m T < +oo)%E -> IG m hmn E = 0%E ->
  (forall K : set XT, compact K -> IG m hmn K = 0%E ->
    VV m T (pre K) = 0%E) ->
  VV m T (pre E) = 0%E.
Proof.
move=> hTF hTFini hE hComp.
have [hm [hr ht]] := @nu_variation_total R h2 n Full hFull nu m T hTF hTFini.
have hRegular := @integral_geometric_measure_borel_regular R n m hmn 1%E
  (lexx _).
have [B [hEB [hB eB]]] := borel_regular_cover hRegular E.
have hB0 : IG m hmn B = 0%E by rewrite -eB.
have hBX : @borel_set XT B.
  exact: ((@inner_own_norm_borel_iff R X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) B).1 hB).
have hBT : borel_set (pre B).
  exact: (@continuous_borel_preimage UT XT set_val
    (@set_type_val_continuous XT Full) B hBX).
have hBMeas : measure_measurable (VV m T) (pre B).
  exact: (@borel_regular_borel_measurable R UT _ hm
    (radon_borel_regular hm hr) _ hBT).
have hBFin : (VV m T (pre B) < +oo)%E.
  apply: le_lt_trans (measure_mono hm (subsetT _)) _.
  by rewrite ht.
have hVB : VV m T (pre B) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hm _) andbT.
  apply: (radon_finite_measurable_inner_least hm hr hBMeas hBFin)
    => L hL hLB.
  pose K := set_val @` L.
  have hK : @compact XT K.
    exact: (@continuous_compact UT XT set_val L
      (@continuous_subspaceT UT XT L set_val
        (@set_type_val_continuous XT Full)) hL).
  have hK0 : IG m hmn K = 0%E.
    apply: (measure_null_subset
      (@integral_geometric_measure_is_measure R n m hmn 1%E (lexx _)) _ hB0).
    by move=> _ [y hy <-]; exact: (hLB y hy).
  have hLK : L `<=` pre K by move=> x hx; exists x.
  apply: le_trans (measure_mono hm hLK) _.
  by rewrite (hComp K hK hK0).
apply: (measure_null_subset hm _ hVB).
by move=> x hx; exact: (hEB (set_val x) hx).
Qed.

(** Source for [nu_deformation_integral_geometric_compact_cycle_claim]:
    the compact-cycle part of (4.2.14)^nu, Federer 4.2.26, p. 431,
    corresponding to the positive-degree normal cycle in 4.2.14,
    p. 411. The boundary vanishes as an actual current here. *)
Definition nu_deformation_integral_geometric_compact_cycle_claim j : Prop :=
  forall (hmn : (j.+1 < n)%N) (T : C j.+1) (K : set XT),
    (0 < nu)%N -> flatMod j.+1 T -> (Mnu j.+1 T < +oo)%E ->
    bd j T = 0 -> compact K -> IG j.+1 (ltnW hmn) K = 0%E ->
    VV j.+1 T (pre K) = 0%E.

(** Source for [nu_deformation_integral_geometric_null_from_cycles]:
    for the modular theorem on p. 431 of Federer 4.2.26, use the
    decomposition into rectifiable terms in 4.1.24, p. 381, in
    place of the ordinary flat representation of 4.1.18.
    The boundary term vanishes in top degree by 4.1.10. *)
Theorem nu_deformation_integral_geometric_null_from_cycles j
    (T : C j.+1) (hmn : (j.+1 <= n)%N) (E : set X) :
  nu_deformation_integral_geometric_compact_cycle_claim j ->
  (0 < nu)%N -> flatMod j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  IG j.+1 hmn E = 0%E -> VV j.+1 T (pre E) = 0%E.
Proof.
move=> hCyc hNu hTF hTFin hE.
apply: (@nu_deformation_integral_geometric_reduce_compact j.+1
  T hmn E hTF hTFin hE) => K hK hK0.
have [J [A [B [hA [hB eT]]]]] := hTF.
pose Z := bd j.+1 B.
have eZ : Z = T - A by rewrite eT -/Z [A + Z]addrC addrK.
have hAR : @is_rectifiable_current R h2 n Full hFull j.+1 A by exists J.
have hAI := rectifiable_current_is_integral_flat hAR.
have hAFin := le_lt_trans (nu_mass_le_rect_mass nu hA)
  (rectifiable_current_finite_mass hA).
have hZI : flatMod j.+1 Z.
  rewrite eZ; exact: nu_gif_sub hTF hAI.
have hZFin : (Mnu j.+1 Z < +oo)%E.
  rewrite eZ; exact: nu_mass_sub_finite hTF hAI hTFin hAFin.
have hA0 := @nu_deformation_integral_geometric_rectifiable_null R h2 n
  j.+1 nu A hmn K hNu (ltn0Sn j) hAR hK0.
have hZ0 : VV j.+1 Z (pre K) = 0%E.
  case: (ltnP j.+1 n) => [hLt|hGe].
  - have hK0' : IG j.+1 (ltnW hLt) K = 0%E.
      by rewrite (bool_irrelevance (ltnW hLt) hmn).
    exact: (hCyc hLt Z K hNu hZI hZFin (current_boundary_squared B) hK hK0').
  have en : j.+1 = n by apply/eqP; rewrite eqn_leq hmn hGe.
  have hBZ : B = 0.
    apply: (@current_above_dimension R h2 n j.+2 _ Full hFull).
    by rewrite -en ltnSn.
  have e0 : Z = 0 by rewrite /Z hBZ linear0.
  have [hm [_ ht]] := nu_variation_total hZI hZFin.
  apply/eqP; rewrite eq_le (measure_nonnegative hm _) andbT.
  apply: le_trans (measure_mono hm (subsetT _)) _.
  by rewrite ht e0 nu_deformation_zero_mass.
have [hmT _] := nu_variation_total hTF hTFin.
apply/eqP; rewrite eq_le (measure_nonnegative hmT _) andbT.
rewrite eT -/Z.
apply: le_trans (nu_variation_subadditive hAI hZI hAFin hZFin _) _.
by rewrite hA0 hZ0 adde0.
Qed.
End NuGeometricOuterReduction.
