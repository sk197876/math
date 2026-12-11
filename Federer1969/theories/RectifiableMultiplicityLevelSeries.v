(** Federer 4.1.28, p. 386, proof of (4) implies (3).
    The current is the mass-convergent sum of the positive integer
    multiples of the currents with field eta/j on its jth level. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace AlternatingForms AlternatingPairing
  CurrentSpaces CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm CurrentMassSealed
  CurrentDensityUP CurrentOpenTotalDensityArithmetic CurrentPartialDensityTotalRepresentative
  CurrentCarriedAmbientDensityVariation DisjointCurrentDensityMassSeries
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionSourcePostcomposition
  PartialZeroExtension PartialZeroExtensionLaws CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasurableRestrictionTransfer MeasurableAlmostModification MeasurableExtendedGraphLevel
  MeasurableFunctionUP MeasureLpMembershipUP MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP ExtendedRealOrderTopology RestrictedIntegralIdentity
  BorelRegularMeasureUP TopologicalBorel InnerOwnNormTopology HausdorffClosedCoverAgreement
  HausdorffMeasure RectifiableCurrentCharacterisationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section LevelSeries.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation IT := ([the metricType R of inner_metric_space (@euclidean_inner_productP R n)]).
Local Notation H := (@hausdorff_measure R IT m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Cur := (@current_space R h2 n U hU m).
Local Notation act := (@current_value R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable B : set X.
Variable eta : partial_function X (real_norm_metric_space hVN).

(** Source for [rectifiable_multiplicity_level]: the set B intersected
    with the jth level of the original field's exterior norm, in 4.1.28,
    p. 386. A point with undefined field belongs to none of the levels. *)
Definition rectifiable_multiplicity_level (j : nat) : set X :=
  [set x | exists v : V, partial_function_graph eta x v /\ EN v = j%:R] `&` B.

(** Source for [rectifiable_multiplicity_level_unit]: the vector eta/j
    used on its positive multiplicity level in 4.1.28, p. 386, has
    exterior norm one at every point of the level. *)
Lemma rectifiable_multiplicity_level_unit i x (v : V) :
  rectifiable_multiplicity_level i.+1 x -> partial_function_graph eta x v ->
  EN (((i.+1)%:R : R)^-1 *: v) = 1.
Proof.
move=> [[w [hw he]] _] hv.
have evw : v = w := partial_function_single_valued hv hw.
have hp : (0 < (i.+1)%:R :> R) by rewrite ltr0n.
have hi : (0 <= ((i.+1)%:R : R)^-1) by rewrite invr_ge0; exact: ltW hp.
rewrite evw /exterior_norm inner_normZ (ger0_norm hi).
change (((i.+1)%:R : R)^-1 * EN w = 1).
by rewrite he (mulVf (lt0r_neq0 hp)).
Qed.

(** Source for [is_rectifiable_multiplicity_level_series]: the sum in
    Federer 4.1.28, p. 386. Its terms use the given partial field on
    each positive level. Mass convergence concerns all sufficiently
    long integer prefixes. *)
Definition is_rectifiable_multiplicity_level_series (T : Cur) (S : nat -> Cur) : Prop :=
  (forall i, measure_measurable H (rectifiable_multiplicity_level i.+1) /\
      forall phi, is_measure_integral (measure_restrict H (rectifiable_multiplicity_level i.+1))
        (partial_function_source_postcompose eta
          (fun x v => (pairing (((i.+1)%:R : R)^-1 *: v) (ev phi x))%:E))
        (act (S i) phi)%:E) /\
    forall e : R, 0 < e -> exists N, forall k, (N <= k)%N ->
      (M (T - \sum_(i < k) ((val i).+1)%:R *: S i) < e%:E)%E.

(** Source for [rectifiable_multiplicity_level_series]: in 4.1.28, p. 386,
    sum the currents with multiplicity j on B intersected with |eta| = j.
    Every test integral uses the original partial field on its exact level.
    Index i starts at zero and corresponds to the printed integer j = i+1. *)
Theorem rectifiable_multiplicity_level_series (T : Cur) :
  measure_measurable H B ->
  is_measure_lp_function (measure_restrict H B) 1%R eta ->
  (forall phi, is_measure_integral (measure_restrict H B)
    (partial_function_source_postcompose eta (fun x v => (pairing v (ev phi x))%:E))
    (act T phi)%:E) ->
  measure_almost_everywhere_on H B [set x | exists v : V, exists j : nat,
    partial_function_graph eta x v /\ simple v /\ (0 < j)%N /\ EN v = j%:R] ->
  exists S : nat -> Cur, is_rectifiable_multiplicity_level_series T S.
Proof.
move=> hB hLp hAction hInteger.
pose mu := measure_restrict H B.
have hH := @hausdorff_measure_is_measure R IT m.
have hm : is_measure mu := measure_restrict_is_measure hH B.
pose P := [set x | exists v : V, exists j : nat,
  partial_function_graph eta x v /\ simple v /\ (0 < j)%N /\ EN v = j%:R].
have hGood : measure_almost_everywhere mu P := hInteger.
have [g [hExt [hGLp hGAction]]] :=
  @current_partial_density_total_representative R h2 n m U hU mu hm eta T hLp hAction.
pose E := fun i : nat => [set x | exists v : V, partial_function_graph eta x v /\
  EN v = (i.+1)%:R].
have [b hb] := @current_total_lone_mass_summable R h2 n m mu hm g hGLp.
have hMeas i : measure_measurable mu (E i).
  pose W := [set x | partial_function_graph (real_total_integrand (fun x => VN (g x))) x
    ((i.+1)%:R : R)%:E].
  have hW : measure_measurable mu W := @measurable_extended_graph_level R X mu
    (real_total_integrand (fun x => VN (g x))) ((i.+1)%:R : R)%:E hm hb.1.
  apply: (@measurable_set_null_modification R X mu hm W (E i) (~` P) hGood _ hW)
    => x hn.
  have [v [j [hv [hs [hj he]]]]] : P x by apply: contrapT => h; exact: hn h.
  have hg : g x = v := hExt x v hv.
  have hN := @current_simple_vector_euclidean_norm R h2 n m v (fun _ => hs).
  split.
  - move=> h; have hvn := (real_total_integrand_graph (fun x => VN (g x)) x _).1 h.
    exists v; split; first exact hv.
    rewrite hg hN in hvn; exact: EFin_inj hvn.
  - move=> [w [hw hew]]; have ew : w = v := partial_function_single_valued hw hv.
    apply/(real_total_integrand_graph (fun x => VN (g x)) x _).
    by rewrite hg hN -ew hew.
have hDisjoint i j x : E i x -> E j x -> i = j.
  move=> [u [hu hi]] [v [hv hj]].
  have eu : u = v := partial_function_single_valued hu hv.
  rewrite eu in hi.
  have e : ((i.+1)%:R : R) = (j.+1)%:R := eq_trans (esym hi) hj.
  have he : (i.+1 == j.+1)%N.
    by rewrite -(@eqr_nat R) e eqxx.
  exact: succn_inj (eqP he).
have hCover : measure_almost_everywhere mu [set x | exists i, E i x].
  apply: (measure_almost_everywhere_mono hm _ hGood) => x [v [j [hv [_ [hj he]]]]].
  case: j hj he => [|i] // hj he; exists i,v; by split.
have hBorel : @is_current_density_borel_measure R n mu.
  move=> A ho; apply: measure_restrict_measurable.
  apply: (borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R IT m)).
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) A).2 (open_borel_set ho).
have [Q hQ] := @current_disjoint_density_pieces_exist R h2 n m U hU mu hm g hGLp E hMeas hBorel.
pose S := fun i : nat => ((i.+1)%:R : R)^-1 *: Q i.
exists S; split.
- move=> i; have hE := hMeas i.
  split; first exact: (@measurable_restriction_intersection_transfer R X H hH B (E i) hB hE).
  have hRestr : measure_restrict H (rectifiable_multiplicity_level i.+1) = measure_restrict mu (E i).
    apply: funext => A; rewrite /mu /measure_restrict.
    have he : rectifiable_multiplicity_level i.+1 `&` A = B `&` (E i `&` A).
      apply/seteqP; split=> [x [[hi hx] ha]|x [hx [hi ha]]]; by split=> //; split.
    by rewrite he.
  move=> phi; rewrite hRestr.
  apply: (@restricted_integral_zero_extension_iff R X mu hm (E i) _ _ hE).2.
  pose c : R := ((i.+1)%:R)^-1.
  have hS := @current_open_total_density_scale R h2 n m U hU mu hm _
    (Q i) c (hQ i) phi.
  apply: (measure_integral_almost_equal hm hS).
  apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain hLp.2.1.1))
    => x [v hv].
  pose z := (pairing (c *: (@CharacteristicFunction.value R X (E i) x *: g x)) (ev phi x))%:E.
  exists z; split; first exact: (real_total_integrand_graph _ x _).2 (erefl _).
  apply/partial_function_zero_extension_graph.
  case: (pselect (E i x)) => hx.
  + left; split; first exact hx.
    apply/partial_function_source_postcompose_graph; exists v; split; first exact hv.
    by rewrite /z (characteristic_on_set (@CharacteristicFunction.laws R X (E i)) hx)
      scale1r (hExt x v hv).
  + right; split; first exact hx.
    by rewrite /z (characteristic_off_set (@CharacteristicFunction.laws R X (E i)) hx)
      scale0r scaler0 (bil0l (@pairing_bilinear R X R^o m)).
- have hConvergence := @current_disjoint_density_mass_series R h2 n m U hU mu hm
    g hGLp E hMeas T Q hDisjoint hCover hGAction hQ.
  have hTerm (i : nat) : (i.+1)%:R *: S i = Q i.
    have hn : ((i.+1)%:R : R) != 0 by rewrite pnatr_eq0.
    by rewrite /S scalerA (mulfV hn) scale1r.
  move=> e he; have [N hN] := hConvergence e he.
  exists N => k hk.
  have hSum : \sum_(i < k) ((val i).+1)%:R *: S i = \sum_(i < k) Q i.
    apply: eq_bigr => i _; exact: hTerm.
  by rewrite hSum; exact: hN k hk.
Qed.
End LevelSeries.

(** Source for [integer_tangent_current_multiplicity_level_series]: condition
    (4) of 4.1.28, p. 385, supplies each hypothesis for the displayed
    reduction on p. 386. The original open set and test forms are used. *)
Corollary integer_tangent_current_multiplicity_level_series (R : realType)
    (h2 : (1+1 : R) != 0) n m (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  exists B : set (R_n R n),
  exists eta : partial_function (R_n R n)
    (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)),
  exists S : nat -> @current_space R h2 n U hU m,
    @is_rectifiable_multiplicity_level_series R h2 n m U hU B eta T S.
Proof.
move=> [B [hB [_ [_ [eta [hLp [ha hg]]]]]]].
exists B, eta.
apply: (@rectifiable_multiplicity_level_series R h2 n m U hU B eta T hB hLp ha).
apply: (measure_almost_everywhere_mono
  (measure_restrict_is_measure (@hausdorff_measure_is_measure R
    [the metricType R of inner_metric_space (@euclidean_inner_productP R n)] m) B) _ hg)
  => x [v [j [hv [hs [hj [he _]]]]]].
exists v,j; by split=> //; split=> //; split.
Qed.
