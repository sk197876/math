(** Federer (1969), 4.2.15, p. 412, first paragraph: the set of
    points at which ||T|| has m dimensional upper density zero has
    ||T|| measure zero.  Federer proves ||T|| C = 0 for
    C = {a : Theta^*m(||T||,a) < eta} by covering C with disjoint
    small balls B(a_i,r_i) from 2.8.18 at which the local
    replacement applies, and by comparing M(T) with the mass of
    R_rho = T + sum_i [S_i - T restricted to B(a_i,r_i)].  Here the
    Vitali relation of 2.8.18 for ||T|| on R^n is applied to the
    centred balls carrying a local replacement of radius below rho;
    the comparison is made on each test form phi with M(phi) <= 1
    through finite subfamilies (BoundaryRectifiabilityFiniteFamily),
    in place of the flat norm F_K and the lower semicontinuity of M.
    The set {Theta^*m = 0} is used in place of {Theta^*m < eta};
    it is all that 3.3.15 requires on p. 412. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finmap classical_sets cardinality reals constructive_ereal topology ring lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentMassUP ExtendedSupremumUP
  CurrentTestExteriorDerivative
  CurrentGlobalComassSealed CurrentMassTestBound CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP IntegralCurrentInclusions
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentMeasurableRestrictionWhole CurrentSlicesUP CurrentPointEvaluation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation MeasurePushforward MeasureUP
  MeasureBasic MeasureSplit RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP TopologicalBorel InnerOwnNormTopology
  MetricClosedBalls MetricDensities MetricDensityZero MetricDiameterUP
  MetricDiameter
  CoveringRelationUP CenteredBallRelations CoveringRelationFineness
  EuclideanFiniteMeasureVitali EuclideanBallVolume MeasureIndexedCover
  VitaliMassObstruction NonnegativeSum MeasureRestriction MeasureAlmostUP
  MetricDensityNumericalBounds
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityBallMass BoundaryRectifiabilityLocalReplacement
  BoundaryRectifiabilityFiniteFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DensityNullArithmetic.
Variable R : realType.

(** Source for [density_null_rearrange]: scalar rearrangement in
    Federer 4.2.15, p. 412. *)
Lemma density_null_rearrange (a Mt t : R) :
  a <= Mt - t / 2 -> t <= 2 * (Mt - a).
Proof. by move=> h; lra. Qed.

(** Source for [density_null_rearrange_back]: scalar rearrangement in
    Federer 4.2.15, p. 412. *)
Lemma density_null_rearrange_back (a Mt t : R) :
  t <= 2 * (Mt - a) -> a <= Mt - t / 2.
Proof. by move=> h; lra. Qed.

(** Source for [density_null_nonpositive]: Mt <= Mt - t/2 gives
    t <= 0, Federer 4.2.15, p. 412. *)
Lemma density_null_nonpositive (Mt t : R) : Mt <= Mt - t / 2 -> t <= 0.
Proof. by move=> h; lra. Qed.

(** Source for [density_null_ball_arith]: the estimate
    S(phi) - Z(d phi) <= f/4 + f/4 on one ball, Federer 4.2.15,
    p. 412. *)
Lemma density_null_ball_arith (x1 x2 f P Q W : R) :
  x1 <= f / 4 -> - P <= x2 -> P <= Q -> Q = W -> W <= 2 * f * 8^-1 ->
  x1 + - x2 <= f / 2.
Proof. by move=> *; lra. Qed.
End DensityNullArithmetic.

Section DensityNull.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation DT k := (@current_test_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation action k := (@current_value R h2 n Full hFull k).
Local Notation UT := (current_domain R n Full).
Variable k : nat.
Variable T : C k.+1.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull k.+1 T.
Hypothesis hCycle : bd k T = 0.
Local Notation hT := hNormal.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n k.+1 Full hFull T hT).
Local Notation hm := (measurable_restriction_variation_measure hT).
Let hFinite := (normal_current_flat_finite_mass hNormal).2.

(** Source for [inner_variation]: ||T|| as a measure on R^n with
    the metric of its inner product, Federer 4.1.7, p. 358, and
    4.1.28(5), p. 385. *)
Definition inner_variation : set IT -> \bar R :=
  @CurrentOpenAmbientVariation.value R h2 n k.+1 Full hFull T hT.

Lemma inner_variation_measure : is_measure inner_variation.
Proof. exact: (current_open_ambient_variation_measure hT). Qed.

(** Source for [inner_variation_borel_regular]: ||T|| is Borel
    regular, Federer 2.2.5, p. 62, and 4.1.7, p. 358. *)
Lemma inner_variation_borel_regular : is_borel_regular_measure inner_variation.
Proof.
have hMeas := current_open_ambient_variation_measure hT.
have hRad := @current_compact_open_ambient_variation_radon R h2 n k.+1 Full
  hFull T hT hNormal.2.
have hBR := radon_borel_regular hMeas hRad.
constructor.
- move=> V hV.
  apply: (borel_regular_borel_measurable hMeas hBR).
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) V).1
    (open_borel_set hV).
- move=> A; have [B [hAB [hB hAB']]] := borel_regular_cover hBR A.
  exists B; split=> //; split=> //.
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).2 hB.
Qed.

Lemma inner_variation_total : inner_variation setT = M k.+1 T.
Proof. exact: (current_open_ambient_variation_total hT). Qed.

Lemma inner_variation_finite : (inner_variation setT < +oo)%E.
Proof. by rewrite inner_variation_total; exact: hFinite. Qed.

(** Source for [inner_ball_preimage]: the closed ball B(x,r) of the
    inner metric is the sublevel set {y : |y - x| <= r} of 4.2.1,
    p. 395. *)
Lemma inner_ball_preimage (x : X) (r : R) :
  (set_val @^-1` (metric_closed_ball (x : IT) r) : set UT) =
  @current_slice_closed_sublevel R n Full (ball_distance x) r.
Proof.
have hSym (z : X) : NX (x - z) = NX (z - x) by rewrite -opprB inner_normN.
apply/seteqP; split=> y;
  rewrite /current_slice_closed_sublevel /ball_distance /metric_closed_ball /=.
- by move=> hy; rewrite -hSym; exact: hy.
- by move=> hy; change (NX (x - set_val y) <= r); rewrite hSym.
Qed.

Lemma inner_variation_ball (x : X) (r : R) :
  inner_variation (metric_closed_ball (x : IT) r) = (ball_mass hT x r)%:E.
Proof.
rewrite /inner_variation (current_open_ambient_variation_actual hT).
rewrite /measure_pushforward -(ball_mass_value hT x hFinite r).
by congr (mu _); exact: inner_ball_preimage.
Qed.

Variable gamma : R.
Hypothesis hgamma : 0 <= gamma.
Hypothesis hIso : forall j, k = j.+1 ->
  @isoperimetric_inequality_with_constant R h2 n gamma j.
Hypothesis hRect : has_rectifiable_ball_boundaries hT.

Local Notation c := (replacement_constant gamma k.+1).

Lemma replacement_constant_gt0 : 0 < c.
Proof.
have h41 : 0 < gamma + 1 by rewrite ltr_wpDl.
have h4 : 0 < 4 * (gamma + 1) * k.+1%:R.
  by rewrite !mulr_gt0 ?ltr0n.
by rewrite /replacement_constant invr_gt0.
Qed.

(** Source for [small_ball_mass_of_zero_density]: if
    Theta^*m(||T||, x) = 0, then ||T|| B(x,delta) < (c delta)^m for
    all small delta > 0, Federer 4.2.15, p. 411, line 15, with
    2.10.19, p. 181. *)
Lemma small_ball_mass_of_zero_density (x : X) :
  upper_metric_density k.+1 inner_variation (x : IT) = 0 ->
  exists d, 0 < d /\ forall delta, 0 < delta < d ->
    ball_mass hT x delta < (c * delta) ^+ k.+1.
Proof.
move=> hx.
have [halpha0 halpha] := euclidean_unit_ball_volumeE R k.+1.
pose alpha := euclidean_unit_ball_volume R k.+1.
pose e := c ^+ k.+1 / (2 * alpha).
have hc := replacement_constant_gt0.
have he : 0 < e by rewrite /e divr_gt0 ?exprn_gt0 // mulr_gt0.
have [d [hd hsmall]] := (metric_upper_density_zero_iff_small k.+1 (x : IT)
  inner_variation_measure).1 hx e he.
exists d; split=> // delta /andP [hdelta hdd].
have := hsmall delta; rewrite hdelta hdd => /(_ isT).
rewrite /metric_ball_density inner_variation_ball.
have hpos : 0 < alpha * delta ^+ k.+1 by rewrite mulr_gt0 ?exprn_gt0.
rewrite inver gt_eqF // -EFinM lee_fin ler_pdivrMr // => h.
apply: (le_lt_trans h); rewrite /e exprMn.
have hP : 0 < c ^+ k.+1 * delta ^+ k.+1 by rewrite mulr_gt0 ?exprn_gt0.
have -> : c ^+ k.+1 / (2 * alpha) * (alpha * delta ^+ k.+1) =
  c ^+ k.+1 * delta ^+ k.+1 / 2.
  by field; rewrite gt_eqF.
lra.
Qed.
(** Source for [full_preimage_inj]: sets of R^n are determined by
    their traces on the current domain U = R^n. *)
Lemma full_preimage_inj (A B : set IT) :
  (set_val @^-1` A : set UT) = set_val @^-1` B -> A = B.
Proof.
move=> h; apply/seteqP; split=> z hz.
- pose y : UT := exist _ z (mem_set (Logic.I : Full z)).
  have hy : (set_val @^-1` A : set UT) y by [].
  by rewrite h in hy.
- pose y : UT := exist _ z (mem_set (Logic.I : Full z)).
  have hy : (set_val @^-1` B : set UT) y by [].
  by rewrite -h in hy.
Qed.

Local Notation Cset :=
  [set a : IT | upper_metric_density k.+1 inner_variation a = 0].

(** Source for [zero_density_test_bound]: Federer 4.2.15, p. 412,
    lines 14–24, tested on one form phi with M(phi) <= 1:
    ||T|| C <= 2 (M(T) - T(phi)), where C is the set of points of
    upper density zero.  The balls B(a_i,r_i) come from the Vitali
    relation of 2.8.18, p. 152, with radii r_i < rho, where rho is
    chosen from the comass of d phi. *)
Lemma zero_density_test_bound (phi : DT k.+1) :
  (@CurrentGlobalComass.value R h2 n k.+1 Full
    (@current_test_value R h2 n Full hFull k.+1 phi) <= 1)%E ->
  (inner_variation Cset <=
    (2 * (fine (M k.+1 T) - action k.+1 T phi))%:E)%E.
Proof.
move=> hphi.
pose Mt := fine (M k.+1 T).
have hMt : M k.+1 T = Mt%:E.
  by rewrite fineK // ge0_fin_numE ?current_mass_nonnegative.
pose dphi := @current_test_exterior_derivative R h2 n k.+1 Full hFull phi.
have [aphi [ha hcom]] :=
  @current_test_positive_comass_bound R h2 n k.+2 Full hFull dphi.
pose rho := (8 * aphi)^-1.
have hrho : 0 < rho by rewrite invr_gt0 mulr_gt0.
have hap : aphi * rho = 8^-1.
  by rewrite /rho invfM mulrCA divff ?gt_eqF // mulr1.
have hc := replacement_constant_gt0.
pose Crel (x : IT) (B : set IT) := exists r, (0 < r < rho) /\
  B = metric_closed_ball x r /\ exists (S : C k.+1) (Z : C k.+2),
    (M k.+1 S <= (ball_mass hT x r / 4)%:E)%E /\
    bd k.+1 Z = S - ball_restriction hT x r /\
    (M k.+2 Z <= (2 * r * ball_mass hT x r)%:E)%E.
have hCV x B : Crel x B -> centered_closed_ball_relation x B.
  by move=> [r [/andP [hr _] [-> _]]]; exists r.
have hFine x : Cset x -> covering_relation_fine_at Crel x.
  move=> hx; apply/(covering_relation_fine_iff_small_diameter Crel x).2.
  move=> eps heps.
  have [d [hd hsmall]] := small_ball_mass_of_zero_density hx.
  pose mn := Num.min d (Num.min rho (eps / 3)).
  have hm1 : 0 < mn by rewrite !lt_min hd hrho divr_gt0.
  have hle1 : mn <= d by rewrite ge_min lexx.
  have hle2 : mn <= rho by rewrite !ge_min lexx !orbT.
  have hle3 : mn <= eps / 3 by rewrite !ge_min lexx !orbT.
  pose delta := mn / 2.
  have hdelta : 0 < delta by rewrite divr_gt0.
  have hdd : delta < d by rewrite /delta; lra.
  have hfd : ball_mass hT x delta < (c * delta) ^+ k.+1.
    by apply: hsmall; rewrite hdelta hdd.
  have [r [/andP [hr0 hrd] [S [Z [hS [hZB hZ]]]]]] :=
    @ball_local_replacement R h2 n k T hNormal hCycle x gamma delta hgamma
      hIso (hRect x) hdelta hfd.
  exists (metric_closed_ball (x : IT) r); split.
    exists r; split; first by rewrite hr0 /=; rewrite /delta in hrd; lra.
    by split=> //; exists S, Z.
  apply: (@le_lt_trans _ _ (r + r)%:E).
    apply: (metric_diameter_least (extended_metric_diameter_specification _)).
    - by rewrite lee_fin; lra.
    - move=> y z hy hz; rewrite lee_fin.
      exact: metric_closed_ball_diameter_bound hy hz.
  by rewrite lte_fin; rewrite /delta in hrd; lra.
have hV := euclidean_finite_measure_centered_vitali inner_variation_measure
  inner_variation_borel_regular inner_variation_finite.
have [G [hGC [hGcount [hGdisj hGnull]]]] :=
  @vitali_relation_selection R _ inner_variation _ hV Crel Cset hCV hFine.
have hCU := null_remainder_measure_cover_bound inner_variation_measure hGnull.
have hUsum := @measure_indexed_cover R IT [the choiceType of set IT]
  inner_variation inner_variation_measure (\bigcup_(S in G) S) G idfun
  hGcount (fun _ h => h).
apply: (le_trans hCU); apply: (le_trans hUsum).
apply: nonnegative_sum_least => B hB.
pose s := map (fun D : set IT => (set_val @^-1` (D : set XT) : set UT))
  (enum_fset B).
have hData (D : set IT) : D \in B -> exists x r, (0 < r < rho) /\
    D = metric_closed_ball (x : IT) r /\ exists (Sx : C k.+1) (Zx : C k.+2),
    (M k.+1 Sx <= (ball_mass hT x r / 4)%:E)%E /\
    bd k.+1 Zx = Sx - ball_restriction hT x r /\
    (M k.+2 Zx <= (2 * r * ball_mass hT x r)%:E)%E.
  move=> hSB; have [x [_ [r hr]]] := hGC D (hB D hSB).
  by exists x, r.
have hPre (D : set IT) : D \in B -> exists x r,
    (set_val @^-1` D : set UT) =
      @current_slice_closed_sublevel R n Full (ball_distance x) r.
  move=> hSB; have [x [r [_ [hS _]]]] := hData D hSB.
  by exists x, r; rewrite hS inner_ball_preimage.
have hsMeasurable A : A \in s -> measure_measurable mu A.
  move=> /mapP [S hSB ->]; have [x [r ->]] := hPre S hSB.
  exact: (@current_slice_closed_sublevel_measurable R h2 n Full hFull
    (ball_distance x) (ball_distance_continuous (a:=x)) k.+1 T hT r).
have hsUniq : uniq s.
  rewrite map_inj_in_uniq ?fset_uniq // => S S' _ _.
  exact: full_preimage_inj.
have hsDisjoint A A' : A \in s -> A' \in s -> A != A' -> A `&` A' = set0.
  move=> /mapP [S hSB ->] /mapP [S' hSB' ->] hNe.
  have hSS' : S <> S' by move=> hEq; move: hNe; rewrite hEq eqxx.
  have h0 := hGdisj S S' (hB S hSB) (hB S' hSB') hSS'.
  apply/seteqP; split=> [y [hy hy']|y //].
  have : (S `&` S') (set_val y) by split.
  by rewrite h0.
have hsBound A (hA : measure_measurable mu A) : A \in s ->
    action k.+1 (@current_measurable_restriction R h2 n k.+1 Full hFull T hT
      A hA) phi <= fine (mu A) / 2.
  move=> /mapP [S hSB hAS]; subst A.
  have [x [r [/andP [hr0 hrrho] [hSball [Sx [Zx [hSx [hZB hZ]]]]]]]] :=
    hData S hSB.
  have hpre : (set_val @^-1` S : set UT) =
      @current_slice_closed_sublevel R n Full (ball_distance x) r.
    by rewrite hSball inner_ball_preimage.
  rewrite (@current_measurable_restriction_set_congruence R h2 n k.+1 Full
    hFull T hT _ _ hA (@current_slice_closed_sublevel_measurable R h2 n Full
    hFull (ball_distance x) (ball_distance_continuous (a:=x)) k.+1 T hT r)
    hpre).
  rewrite hpre.
  change (action k.+1 (ball_restriction hT x r) phi <=
    ball_mass hT x r / 2).
  pose f := ball_mass hT x r.
  have hf0 : 0 <= f := ball_mass_ge0 hT x hFinite r.
  have hQ : ball_restriction hT x r = Sx - bd k.+1 Zx.
    by rewrite hZB opprB addrC subrK.
  rewrite hQ linearD hom_addE current_value_negate current_boundary_evaluation.
  have hS1 : action k.+1 Sx phi <= f / 4.
    have := @current_mass_unit_test_upper R h2 n k.+1 Full hFull Sx phi hphi.
    by move/le_trans => /(_ _ hSx); rewrite lee_fin.
  have hZfin : (M k.+2 Zx < +oo)%E by apply: (le_lt_trans hZ); rewrite ltry.
  have hZm : M k.+2 Zx = (fine (M k.+2 Zx))%:E.
    by rewrite fineK // ge0_fin_numE ?current_mass_nonnegative.
  have hb : fine (M k.+2 Zx) <= 2 * r * f by rewrite -lee_fin -hZm.
  have hZ1 := @current_finite_mass_test_bound R h2 n k.+2 Full hFull Zx dphi
    aphi (fine (M k.+2 Zx)) hZm ha hcom.
  move: hZ1; rewrite ler_norml => /andP [hZ1 _].
  have hb2 : aphi * fine (M k.+2 Zx) <= aphi * (2 * r * f).
    by apply: ler_wpM2l; [exact: ltW|exact: hb].
  have har : aphi * r <= 8^-1 by rewrite -hap ler_wpM2l // ltW.
  have hEq : aphi * (2 * r * f) = 2 * f * (aphi * r) by ring.
  have h8 : 2 * f * (aphi * r) <= 2 * f * 8^-1.
    by apply: ler_wpM2l; [lra|exact: har].
  rewrite -/f -/dphi.
  exact: (density_null_ball_arith hS1 hZ1 hb2 hEq h8).
have hFam := @restriction_family_action_bound R h2 n k.+1 Full hFull T hT Mt
  hMt phi hphi s hsMeasurable hsUniq hsDisjoint hsBound.
have hSumEq : \sum_(S <- B) inner_variation (idfun S) =
    (\sum_(A <- s) fine (mu A))%:E.
  rewrite big_map -sumEFin; apply: eq_big_seq => S hSB /=.
  have [x [r hpre]] := hPre S hSB.
  rewrite /inner_variation (current_open_ambient_variation_actual hT).
  by rewrite /measure_pushforward hpre (ball_mass_value hT x hFinite r).
rewrite hSumEq lee_fin -/Mt; exact: density_null_rearrange hFam.
Qed.

(** Source for [zero_density_null]: ||T|| {a : Theta^*m(||T||,a) = 0}
    = 0, Federer 4.2.15, p. 412, lines 14–24 (with
    {Theta^*m < eta} replaced by {Theta^*m = 0}). *)
Theorem zero_density_null : inner_variation Cset = 0%E.
Proof.
have hC0 := measure_nonnegative inner_variation_measure Cset.
have hCfin : (inner_variation Cset < +oo)%E.
  apply: le_lt_trans inner_variation_finite.
  exact: (measure_mono inner_variation_measure (subsetT _)).
pose cC := fine (inner_variation Cset).
have hcC : inner_variation Cset = cC%:E by rewrite fineK // ge0_fin_numE.
pose Mt := fine (M k.+1 T).
have hMt : M k.+1 T = Mt%:E.
  by rewrite fineK // ge0_fin_numE ?current_mass_nonnegative.
have hAll (phi : DT k.+1) :
    (@CurrentGlobalComass.value R h2 n k.+1 Full
      (@current_test_value R h2 n Full hFull k.+1 phi) <= 1)%E ->
    action k.+1 T phi <= Mt - cC / 2.
  move=> hphi; have := zero_density_test_bound hphi.
  by rewrite hcC lee_fin -/Mt; exact: density_null_rearrange_back.
have hM : (M k.+1 T <= (Mt - cC / 2)%:E)%E.
  apply: (extended_supremum_least
    (@CurrentMass.laws R h2 n k.+1 Full hFull T)) => z [phi [hphi <-]].
  by rewrite lee_fin; exact: hAll.
rewrite hMt lee_fin in hM.
have hcC0 : 0 <= cC by rewrite -lee_fin -hcC.
have -> : inner_variation Cset = 0%:E.
  rewrite hcC; congr EFin; apply/eqP; rewrite eq_le hcC0 andbT.
  exact: density_null_nonpositive hM.
by [].
Qed.
(** Source for [positive_upper_density_ae]: Theta^*m(||T||, a) > 0
    for ||T|| almost all a, in the form of the hypothesis of 3.3.15,
    p. 251, with W = R^n, as used in Federer 4.2.15, p. 412,
    line 25. *)
Theorem positive_upper_density_ae :
  measure_almost_everywhere_on inner_variation setT
    [set a | (0 < upper_metric_density k.+1
      (measure_restrict inner_variation setT) a)%E].
Proof.
have hRes : measure_restrict inner_variation setT = inner_variation.
  by apply: funext => A; rewrite /measure_restrict setTI.
rewrite /measure_almost_everywhere_on hRes.
apply/eqP; rewrite eq_le (measure_nonnegative inner_variation_measure) andbT.
rewrite -[X in (_ <= X)%E]zero_density_null.
apply: (measure_mono inner_variation_measure).
move=> a [_ hNot] /=.
have h : (upper_metric_density k.+1 inner_variation a <= 0)%E.
  by rewrite leNgt; apply/negP => h0; apply: hNot.
apply/eqP; rewrite eq_le h /=.
exact: (metric_densities_nonnegative k.+1 a inner_variation_measure).2.
Qed.
End DensityNull.
