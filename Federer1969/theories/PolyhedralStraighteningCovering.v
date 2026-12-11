(** Federer (1969), 4.2.19, p. 416, line 24, to p. 417, line 6: the
    construction of g and Psi.  "Accordingly 2.8.18 allows us to cover
    ||R|| almost all of R^n by a sequence of disjoint balls
    B(b_i, r_i) c R^n ~ spt dR, with 4 r_i < delta, for which there
    exist Psi_i in P_m(R^n) and diffeomorphisms h_i ...  We choose a
    positive integer k ... let g = h_1 o h_2 o ... o h_k, observe that
    Lip(g) <= t^-1, Lip(g^-1) <= t^-1 ... and that
    T = g# R - sum_(i=1)^k Psi_i satisfies M(T) < 3 (t^-m - 1) M(R)."
    The file derives [polyhedral_straightening_covering_statement] in
    degree m = j + 1 from the local step
    [straightening_local_step_statement], through the finite family of
    [straightening_finite_family], the composite of
    [straightening_composition], and the mass estimate on the partition
    of R^n into the balls and the remainder (4.1.7, p. 356, 4.1.14,
    p. 371, and 4.1.15, p. 372).  The mass bound is an arbitrary
    kappa > 0 in place of 3 (t^-m - 1) M(R). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct LipschitzUP
  LipschitzBasic MetricClosedBalls CurrentDomain CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic CurrentMassRepresentation
  CurrentMassFiniteSumBound CurrentFiniteMassLinearBound
  CurrentSliceFlatLength FlatCurrentsUP FlatCurrentUnion NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  CurrentSupportLinearUnion CurrentSupportExtensionality
  CurrentWholeSupportClosed CurrentSlicesUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionWhole
  CurrentMeasurableFinitePartitionMass MeasureUP MeasureBasic MeasureSplit
  MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureCountableClosure VectorSetSum EuclideanClosedSupportTube
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzFiniteSum CurrentFlatLipschitzSupportAgreement
  FlatBoxRigiditySpace BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityBallMass PolyhedralStraighteningReduction
  PolyhedralStraighteningFinal PolyhedralStraighteningGluing
  PolyhedralStraighteningLocalStatement PolyhedralStraighteningFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningSums.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation flat p := (@is_flat_current R h2 n p Full hFull).
Local Notation Push p g hL T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p Full Full hFull hFull
    g hImage hL T hT).

(** Source for [straightening_sum_polyhedral]: supporting lemma; the
    integral polyhedral chains form a group, Federer 4.1.22, p. 379, so
    Psi = sum_(i<=k) Psi_i is in P_m(R^n), as in 4.2.19, p. 417. *)
Lemma straightening_sum_polyhedral (p N : nat) (P : nat -> C p) :
  (forall i, (i < N)%N ->
    @is_integral_polyhedral_current R h2 n p Full hFull (P i)) ->
  @is_integral_polyhedral_current R h2 n p Full hFull (\sum_(i < N) P i).
Proof.
move=> hP; elim/big_ind: _.
- exact: integral_polyhedral_union_zero.
- exact: integral_polyhedral_union_add.
- by move=> i _; exact: hP i (ltn_ord i).
Qed.

(** Source for [straightening_sum_support]: supporting lemma;
    spt(sum_(i<N) P_i) c union_(i<N) spt P_i, for the support of 4.1.1,
    p. 345; used for spt Psi in Federer 4.2.19, p. 416. *)
Lemma straightening_sum_support (p N : nat) (P : nat -> C p) (x : X) :
  spt p (\sum_(i < N) P i) x -> exists2 i, (i < N)%N & spt p (P i) x.
Proof.
elim: N=> [|N IH].
  rewrite big_ord0=> hx.
  by have := (@current_empty_support_iff_zero R h2 n p Full hFull 0).2
    erefl x hx.
rewrite big_ord_recr /= => hx.
have := @current_support_linear_union R h2 n p Full hFull 1
  (\sum_(i < N) P i) (P N) x.
rewrite scale1r=> /(_ hx) [/IH [i hi hxi]|hxN]; last by exists N.
by exists i=> //; exact: leqW.
Qed.

(** Source for [straightening_lipschitz_local]: supporting lemma; a map
    with Lip(f) <= L is locally Lipschitzian, Federer 2.2.7, p. 64, as
    needed for f# in 4.1.14, p. 371; used for the maps h_i of 4.2.19,
    p. 416. *)
Lemma straightening_lipschitz_local (f : X -> X) (L : R) :
  0 < L -> (forall x y, NX (f x - f y) <= L * NX (x - y)) ->
  @is_locally_metric_lipschitz R XT XT Full f.
Proof.
move=> hL hf; apply: metric_lipschitz_is_local.
exists L; split=> //; split; first exact: ltW.
by move=> x y _ _; exact: hf.
Qed.

(** Source for [straightening_push_sum]: supporting lemma; f#
    commutes with finite sums, Federer 4.1.14, p. 371. *)
Lemma straightening_push_sum (p q : nat) (g : X -> X)
    (hLocal : @is_locally_metric_lipschitz R XT XT Full g)
    (S : 'I_q -> C p) (hS : forall i, flat p (S i))
    (hSum : flat p (\sum_i S i)) :
  Push p g hLocal (\sum_i S i) hSum = \sum_i Push p g hLocal (S i) (hS i).
Proof.
have e : \sum_i S i = \sum_i (fun _ => 1 : R) i *: S i.
  by apply: eq_bigr=> i _; rewrite scale1r.
have hSum' : flat p (\sum_i (fun _ => 1 : R) i *: S i) by rewrite -e.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 n n p Full Full
  hFull hFull g hImage hLocal _ _ hSum hSum' e).
rewrite (@current_flat_lipschitz_weighted_sum R h2 n n p Full Full hFull
  hFull g hImage hLocal q (fun _ => 1) S hS hSum').
by apply: eq_bigr=> i _; rewrite scale1r.
Qed.
End PolyhedralStraighteningSums.

Section PolyhedralStraighteningAssembly.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation flat p := (@is_flat_current R h2 n p Full hFull).
Local Notation Push p g hL T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p Full Full hFull hFull
    g hImage hL T hT).
Variable T : C m.
Hypothesis hN : @is_normal_current R h2 n Full hFull m T.
Local Notation hT := hN.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation restrict A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).

(** Source for [straightening_assembly_mass_bound]: Federer 4.2.19,
    p. 417, the estimate of M(g# R - sum_(i<=k) Psi_i): for disjoint
    closed balls B(b_i, r_i), i < N, with g = h_i on B(b_i, r_i), g(x) = x
    outside their union, and
    M(Psi_i - h_i#[R restr B(b_i, r_i)]) <= c ||R|| B(b_i, r_i),
    one has sum_i ||R|| B(b_i, r_i) <= M(R) and
    M(g# R - sum_i Psi_i) <= c sum_i ||R|| B(b_i, r_i)
      + (M(R) - sum_i ||R|| B(b_i, r_i)),
    through the partition of R^n into the balls and the remainder
    (4.1.7, p. 356), 4.1.14 (p. 371) and 4.1.15 (p. 372). *)
Lemma straightening_assembly_mass_bound (N : nat) (b : nat -> X)
    (r : nat -> R) (f : nat -> X -> X) (Psi : nat -> C m) (g : X -> X)
    (c : R) (hLocal : @is_locally_metric_lipschitz R XT XT Full g)
    (hFlat : flat m T) :
  (forall i k, (i < N)%N -> (k < N)%N -> i <> k -> forall x,
    NX (x - b i) <= r i -> r k < NX (x - b k)) ->
  (forall i, (i < N)%N -> forall x, NX (x - b i) <= r i -> g x = f i x) ->
  (forall x, (forall i, (i < N)%N -> r i <= NX (x - b i)) -> g x = x) ->
  forall hLoc : forall i, (i < N)%N ->
    @is_locally_metric_lipschitz R XT XT Full (f i),
  (forall i (hi : (i < N)%N) (hR : flat m (ball_restriction hT (b i) (r i))),
    (M m (Psi i - Push m (f i) (hLoc i hi) (ball_restriction hT (b i) (r i))
      hR) <= (c * ball_mass hT (b i) (r i))%:E)%E) ->
  \sum_(i < N) ball_mass hT (b i) (r i) <= fine (M m T) /\
  (M m (Push m g hLocal T hFlat - \sum_(i < N) Psi i) <=
    (c * \sum_(i < N) ball_mass hT (b i) (r i) +
      (fine (M m T) - \sum_(i < N) ball_mass hT (b i) (r i)))%:E)%E.
Proof.
move=> hDisj hAgree hFix hLoc hPsi.
have hFin : (M m T < +oo)%E := (normal_current_flat_finite_mass hN).2.
have hm : is_measure mu := measurable_restriction_variation_measure hT.
have hSym (x y : X) : NX (x - y) = NX (y - x).
  by rewrite -opprB inner_normN.
pose sub i := @current_slice_closed_sublevel R n Full (ball_distance (b i))
  (r i).
have hsub i : measure_measurable mu (sub i) :=
  @current_slice_closed_sublevel_measurable R h2 n Full hFull
    (ball_distance (b i)) (ball_distance_continuous (a:=b i)) m T hT (r i).
pose sub' k := if (k < N)%N then sub k else set0.
pose rem : set UT := ~` \bigcup_k sub' k.
have hrem : measure_measurable mu rem.
  apply: measure_measurable_complement.
  apply: (measure_measurable_sequence_union hm)=> k.
  rewrite /sub'; case: ifP=> _; first exact: hsub.
  exact: measure_measurable_empty hm.
pose P (i : 'I_N.+1) : set UT := if (i < N)%N then sub i else rem.
have hP i : measure_measurable mu (P i).
  by rewrite /P; case: ifP=> _; [exact: hsub | exact: hrem].
have hPart : measure_almost_everywhere mu
    [set x | exists i, P i x /\ forall k, P k x -> k = i].
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)).
  move=> x _ /=.
  case: (pselect (exists2 k, (k < N)%N & sub k x))=> [[k hk hx]|hNo].
    have hkN : (k < N.+1)%N by rewrite ltnS ltnW.
    exists (Ordinal hkN); split; first by rewrite /P /= hk.
    move=> i; rewrite /P; case: ifP=> hi hix.
      apply: val_inj=> /=; apply: contrapT=> hne.
      have hxk : NX (set_val x - b k) <= r k := hx.
      have := hDisj _ _ hi hk hne (set_val x) hix.
      by rewrite ltNge hxk.
    by exfalso; apply: hix; exists k=> //; rewrite /sub' hk.
  exists ord_max; split.
    rewrite /P /rem /= ltnn /= => -[k _]; rewrite /sub'.
    case: ifP=> hk hkx; last by case: hkx.
    by apply: hNo; exists k.
  move=> i; rewrite /P; case: ifP=> hi hix.
    by exfalso; apply: hNo; exists i.
  apply: val_inj=> /=; apply/eqP; rewrite eqn_leq -ltnS ltn_ord /=.
  by rewrite leqNgt hi.
pose S (i : 'I_N.+1) := restrict (P i) (hP i).
have [hSum0 hMass0] := @current_measurable_finite_partition_mass R h2 n m
  Full hFull T hT _ P hP hPart.
have hSum : T = \sum_i S i := hSum0.
have hMass : M m T = (\sum_i M m (S i))%E := hMass0.
have hSflat i : flat m (S i).
  have [K hK] := hFlat; exists K.
  exact: (@flat_summable_measurable_restriction_supported R h2 n m Full
    hFull K T hT hFin hK (P i) (hP i)).
have hRflat i : flat m (ball_restriction hT (b i) (r i)).
  have [K hK] := hFlat; exists K.
  exact: (@flat_summable_measurable_restriction_supported R h2 n m Full
    hFull K T hT hFin hK).
have hSumFlat : flat m (\sum_i S i) by rewrite -hSum.
have hPushT : Push m g hLocal T hFlat =
    \sum_i Push m g hLocal (S i) (hSflat i).
  rewrite (@current_flat_lipschitz_pushforward_congruence R h2 n n m Full
    Full hFull hFull g hImage hLocal T (\sum_i S i) hFlat hSumFlat hSum).
  exact: straightening_push_sum.
have hSptT := @current_whole_support_closed R h2 n m hFull T.
have hPushi (i : 'I_N) : Push m g hLocal (S (widen_ord (leqnSn N) i))
    (hSflat (widen_ord (leqnSn N) i)) =
    Push m (f i) (hLoc i (ltn_ord i)) (ball_restriction hT (b i) (r i))
      (hRflat i).
  have hPi : P (widen_ord (leqnSn N) i) = sub i by rewrite /P /= ltn_ord.
  have hspt : spt m (S (widen_ord (leqnSn N) i)) `<=`
      metric_closed_ball (b i : XT) (r i).
    rewrite /S; apply: (@flat_box_restriction_support_trace R h2 n m Full
      hFull T hT (P (widen_ord (leqnSn N) i)) (hP _)
      (metric_closed_ball (b i : XT) (r i))).
    - exact: metric_closed_ball_closed.
    - exact: hSptT.
    move=> z; rewrite hPi=> hz _.
    change (NX (b i - set_val z) <= r i); rewrite hSym; exact: hz.
  have hAg x : spt m (S (widen_ord (leqnSn N) i)) x -> g x = f i x.
    move=> /hspt hx; apply: (hAgree i (ltn_ord i) x).
    by rewrite hSym; exact: hx.
  rewrite (current_flat_lipschitz_support_agreement R h2 n n m Full Full
    hFull hFull g (f i) hImage hImage hLocal (hLoc i (ltn_ord i)) _ _ hAg).
  apply: current_flat_lipschitz_pushforward_congruence.
  rewrite /S /ball_restriction.
  exact: current_measurable_restriction_set_congruence.
have hPN : P ord_max = rem by rewrite /P /= ltnn.
have hDrem : @closed XT (\bigcap_(k in [set k | (k < N)%N])
    ~` [set y | mdist (b k : XT) y < r k]).
  apply: closed_bigI=> k _; apply: open_closedC.
  exact: metric_open_ball_open.
have hsptN : spt m (S ord_max) `<=` \bigcap_(k in [set k | (k < N)%N])
    ~` [set y | mdist (b k : XT) y < r k].
  rewrite /S; apply: (@flat_box_restriction_support_trace R h2 n m Full
    hFull T hT (P ord_max) (hP ord_max)).
  - exact: hDrem.
  - exact: hSptT.
  move=> z; rewrite hPN=> hz _ k hk hlt.
  apply: hz; exists k=> //; rewrite /sub' hk.
  change (NX (set_val z - b k) <= r k).
  by rewrite hSym; exact: ltW hlt.
have hPushN : Push m g hLocal (S ord_max) (hSflat ord_max) = S ord_max.
  apply: polyhedral_straightening_push_fixed=> x /hsptN hx.
  apply: hFix=> k hk; rewrite leNgt; apply/negP=> hlt.
  apply: (hx k hk); change (NX (b k - x) < r k).
  by rewrite hSym.
have hRecomb : Push m g hLocal T hFlat - \sum_(i < N) Psi i =
    \sum_(i < N) (Push m (f i) (hLoc i (ltn_ord i))
      (ball_restriction hT (b i) (r i)) (hRflat i) - Psi i) + S ord_max.
  rewrite hPushT big_ord_recr /= hPushN.
  rewrite (eq_bigr _ (fun i _ => hPushi i)).
  by rewrite sumrB addrAC.
have hMS (i : 'I_N) : M m (S (widen_ord (leqnSn N) i)) =
    (ball_mass hT (b i) (r i))%:E.
  rewrite /S current_measurable_restriction_mass /P /= ltn_ord.
  exact: (ball_mass_value hT (b i) hFin (r i)).
have hMN : M m (S ord_max) = (fine (M m (S ord_max)))%:E.
  rewrite fineK // ge0_fin_numE ?current_mass_nonnegative //.
  apply: le_lt_trans _ hFin.
  rewrite /S current_measurable_restriction_mass.
  rewrite (@current_represented_mass_total R h2 n m Full hFull T hT).
  exact: measure_mono hm _ _ (subsetT _).
have hTot : M m T = (\sum_(i < N) ball_mass hT (b i) (r i) +
    fine (M m (S ord_max)))%:E.
  rewrite hMass big_ord_recr /= (eq_bigr _ (fun i _ => hMS i)).
  by rewrite sumEFin {1}hMN -EFinD.
have hTot' : fine (M m T) = \sum_(i < N) ball_mass hT (b i) (r i) +
    fine (M m (S ord_max)) by rewrite hTot.
have hSN0 : 0 <= fine (M m (S ord_max)).
  exact: fine_ge0 (current_mass_nonnegative _).
split; first lra.
rewrite hRecomb.
have hA : (M m (\sum_(i < N) (Push m (f i) (hLoc i (ltn_ord i))
    (ball_restriction hT (b i) (r i)) (hRflat i) - Psi i)) <=
    (\sum_(i < N) c * ball_mass hT (b i) (r i))%:E)%E.
  apply: current_mass_finite_sum_bound=> i.
  rewrite -opprB current_mass_negate.
  exact: hPsi.
have hB : (M m (S ord_max) <= (fine (M m (S ord_max)))%:E)%E.
  by rewrite -hMN.
have := current_finite_mass_linear_bound 1 hA hB.
rewrite scale1r normr1 mul1r -mulr_sumr=> /le_trans; apply.
by rewrite lee_fin; lra.
Qed.
End PolyhedralStraighteningAssembly.

Section PolyhedralStraighteningCoveringProof.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).

(** Source for [polyhedral_straightening_covering_of_local]: Federer
    4.2.19, p. 416, line 24, to p. 417, line 6: the local step at
    ||R|| almost all points gives the construction of g, g^-1 and
    Psi = sum_(i<=k) Psi_i, in degree m = j + 1, with any bound
    kappa > 0 for M(g# R - Psi). *)
Theorem polyhedral_straightening_covering_of_local (j : nat) :
  @straightening_local_step_statement R h2 n j ->
  @polyhedral_straightening_covering_statement R h2 n j.
Proof.
move=> hLoc hU; have -> : hU = hFull := Prop_irrelevance _ _.
move=> T delta kappa hI hP hdelta hkappa.
have hN : @is_normal_current R h2 n Full hFull j.+1 T :=
  integral_current_is_normal hI.
have hMt0 : 0 <= fine (M j.+1 T) := fine_ge0 (current_mass_nonnegative T).
have hk2 : 0 < kappa / 2 by rewrite divr_gt0.
have [t [ht htd htk]] := straightening_parameter j.+1 hdelta hkappa hMt0.
have /andP [ht0 ht1] := ht.
have [Z [hZ0 hZ]] := hLoc T hN.1.1 t hI hP ht.
have [N [b [r [f [f' [Psi [hEach hDisj hSum]]]]]]] :=
  @straightening_finite_family R h2 n j T hN t delta (kappa / 2) Z hZ0 hZ
    hdelta hk2.
have hti : 0 < t^-1 by rewrite invr_gt0.
have ht1' : 1 <= t^-1 by rewrite invf_ge1 // ltW.
have hD i : (i < N)%N ->
    is_norm_diffeomorphism hNX hNX Full Full (f i) (f' i) 1.
  by move=> hi; have [_ _ _ _ [hd _ _ _ _]] := hEach i hi.
have hLf i : (i < N)%N ->
    forall x y, NX (f i x - f i y) <= t^-1 * NX (x - y).
  by move=> hi; have [_ _ _ _ [_ [hl _] _ _ _]] := hEach i hi.
have hLf' i : (i < N)%N ->
    forall x y, NX (f' i x - f' i y) <= t^-1 * NX (x - y).
  by move=> hi; have [_ _ _ _ [_ [_ hl] _ _ _]] := hEach i hi.
have hF i : (i < N)%N -> forall x, r i <= NX (x - b i) -> f i x = x.
  by move=> hi; have [_ _ _ _ [_ _ hf _ _]] := hEach i hi.
have [g [g' hG]] := @straightening_composition R n t^-1 N b r f f' ht1'
  hD hLf hLf' hF hDisj.
have hSym (x y : X) : NX (x - y) = NX (y - x).
  by rewrite -opprB inner_normN.
have hNX0 (x : X) : 0 <= NX x := real_seminorm_nonnegative hNX.1 x.
exists g, g', (\sum_(i < N) Psi i); split.
- exact: straightening_composite_diffeomorphism hG.
- move=> x y; apply: le_trans (straightening_composite_lipschitz hG x y) _.
  exact: ler_wpM2r.
- move=> x y.
  apply: le_trans (straightening_composite_inverse_lipschitz hG x y) _.
  exact: ler_wpM2r.
- move=> x.
  case: (pselect (exists2 i, (i < N)%N & NX (x - b i) <= r i)).
    move=> [i hi hx]; rewrite (straightening_composite_agree hG hi hx).
    have [hr0 hr4 _ _ [hd _ hFi _ _]] := hEach i hi.
    have [hfx _] := straightening_closed_ball_invariant hd hFi hx.
    have htri : NX (f i x - x) <= NX (f i x - b i) + NX (b i - x).
      have -> : f i x - x = (f i x - b i) + (b i - x) by rewrite addrA subrK.
      exact: (real_seminorm_triangle hNX.1).
    rewrite [NX (b i - x)]hSym in htri; lra.
  move=> hno; rewrite (straightening_composite_fixed hG); last first.
    move=> i hi; rewrite leNgt; apply/negP=> hlt.
    by apply: hno; exists i=> //; exact: ltW.
  rewrite subrr.
  have -> : NX 0 = 0 by rewrite inner_norm0.
  lra.
- move=> x hx; apply: (straightening_composite_fixed hG)=> i hi.
  have [_ _ _ hbd _] := hEach i hi.
  rewrite leNgt; apply/negP=> hlt.
  exact: hbd x (ltW hlt) hx.
- move=> x hfar; apply: (straightening_composite_fixed hG)=> i hi.
  have [hr0 hr4 hbT _ _] := hEach i hi.
  have := hfar (b i) hbT; lra.
- apply: straightening_sum_polyhedral=> i hi.
  by have [_ _ _ _ [_ _ _ [hpoly _] _]] := hEach i hi.
- move=> x /straightening_sum_support [i hi hxi].
  have [hr0 hr4 hbT _ [_ _ _ [_ hspt] _]] := hEach i hi.
  have hxb := hspt x hxi.
  rewrite /euclidean_closed_support_tube.
  have -> : x = b i + (x - b i) by rewrite addrC subrK.
  apply: vector_set_sum_contains=> //=; lra.
- move=> hImage' hLocal hT'.
  have -> : hImage' = hImage := Prop_irrelevance _ _.
  have hLoci i (hi : (i < N)%N) :
      @is_locally_metric_lipschitz R XT XT Full (f i).
    exact: straightening_lipschitz_local hti (hLf i hi).
  have hpow : 1 <= t ^- j.+1.
    by rewrite invf_ge1 ?exprn_gt0 // exprn_ile1 // ltW.
  have hct : 0 <= 2 * (t ^- j.+1 - 1) by rewrite mulr_ge0 // subr_ge0.
  have [hle hM] := @straightening_assembly_mass_bound R h2 n j T hN N b r f
    Psi g (2 * (t ^- j.+1 - 1)) hLocal hT' hDisj
    (fun i hi x hx => straightening_composite_agree hG hi hx)
    (straightening_composite_fixed hG) hLoci
    (fun i hi hR => let: And5 _ _ _ _ hpiece := hEach i hi in
      let: And5 _ _ _ _ hmass := hpiece in ltW (hmass (hLoci i hi) hR)).
  apply: le_lt_trans hM _; rewrite lte_fin.
  have hcS := ler_wpM2l hct hle.
  set c := 2 * (t ^- j.+1 - 1) in hcS htk *.
  clearbody c; clear -hcS htk hSum.
  lra.
Qed.
End PolyhedralStraighteningCoveringProof.
