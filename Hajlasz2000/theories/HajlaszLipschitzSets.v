(** Hajłasz (2000), Theorem 12, p. 237, first assertion for
    W^{1,p}(R^n,R^m), and the decomposition in the proof of Lemma 10,
    p. 236: for an arbitrary representative f of an element of
    W^{1,p}(R^n,R^m) there are closed sets F_0 ⊆ F_1 ⊆ … with
    L^n(R^n ∖ ⋃ F_i) = 0 such that f|F_i is Lipschitzian
    (blueprint, Theorem 5.2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric RealNormUP NormMetric
  NormDifferentialUP HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes EuclideanAdditiveGroup EuclideanLebesgueHaar
  InnerNormedTopology TopologicalBorel MetricClosedBalls LipschitzUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasureRestriction ClosedApproximationUP
  BorelRegularApproximation RealPower TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevGradientLength SobolevVectorMaps.
From Hajlasz2000 Require Import HajlaszBallMeans HajlaszLebesguePoints
  HajlaszPointwise HajlaszMaximal.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [hajlasz_maximal_bound_mono]: E_t ⊆ E_t' for
    t <= t', immediate from the definition of E_t in the blueprint,
    section 2. *)
Lemma hajlasz_maximal_bound_mono (R : realType) (n : nat) (p : R)
    (W : R_n R n -> R) (t t' : R) x :
  t <= t' -> hajlasz_maximal_bound p W t x -> hajlasz_maximal_bound p W t' x.
Proof.
move=> htt' h s hs; apply: le_trans (h s hs) _.
by rewrite ler_wpM2r // real_power_nonnegative.
Qed.

Section ClosedSets.
Variables (R : realType) (n m : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hY := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable hU : forall x : XT, setT x -> norm_domain_interior NX setT x.
Variables (p : R) (f : X -> Y) (Df : X -> Hom X Y).
Hypotheses (hp : 1 < p) (hf : is_vector_sobolev_map hU p f Df).
Local Notation u j := (fun x => f x j).
Local Notation w j := (fun (i : 'I_n) x => Df x (ex i) j).
Local Notation Wl j := (fun x => NX ([ffun i => Df x (ex i) j] : X)).
Local Notation Max j t x := (@hajlasz_maximal_bound R n p (Wl j) t x).

(** Source for [hajlasz_coordinate_lp]: the coordinate functions of
    f belong to L_p(L^n), Hajłasz (2000), section 3, p. 235. *)
Lemma hajlasz_coordinate_lp (j : 'I_m) :
  total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E (u j).
Proof. exact: (hf.2 j).1. Qed.

(** Source for [hajlasz_coordinate_sobolev]: the weak partial
    derivatives of the coordinate functions of f belong to L_p(L^n),
    Gilbarg and Trudinger (2001), (7.16), p. 149, and §7.5,
    p. 153. *)
Lemma hajlasz_coordinate_sobolev (j : 'I_m) (i : 'I_n) :
  total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E (w j i) /\
  has_weak_derivative hU (gt_one_coordinate_multiindex i) (u j) (w j i).
Proof. by split; [exact: ((hf.2 j).2 i)|exact: (hf.1 i j)]. Qed.

(** Source for [hajlasz_coordinate_gradient_lp]: |Df_j| belongs to
    L_p(L^n), Gilbarg and Trudinger (2001), §7.5, p. 153. *)
Lemma hajlasz_coordinate_gradient_lp (j : 'I_m) :
  total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E (Wl j).
Proof.
have h := @gt_sobolev_gradient_length_lp R T n (measure_restrict Leb setT)
  (measure_restrict_is_measure hLeb setT) p (ltW hp)
  (fun x => [ffun i => Df x (ex i) j]).
apply: h=> i.
have e : (fun x => [ffun i => Df x (ex i) j] i) = w j i.
  by apply: funext=> x; rewrite ffunE.
by rewrite e; exact: (hajlasz_coordinate_sobolev j i).1.
Qed.

Section Positive.
Hypothesis hn : (0 < n)%N.

Local Notation G := [set x : T | forall j, hajlasz_lebesgue_point (u j) x].
Local Notation E k := [set x : T | forall j, Max j (k%:R) x].

(** Source for [hajlasz_coordinates_lipschitz]: the inequality
    blueprint 5.2(1), from Lemma 3.3 for each coordinate and
    |v| <= Σ_j |v_j|, Federer 1.7.1, p. 28. *)
Lemma hajlasz_coordinates_lipschitz (k : nat) (x y : T) :
  G x -> G y -> E k x -> E k y ->
  mdist (f x : TY) (f y) <= m%:R*2^+(2*n+4)*k%:R*mdist x y.
Proof.
move=> hx hy hEx hEy.
rewrite !inner_metric_distanceE.
have h := @euclidean_norm_coordinate_sum R m (f x-f y : TY).
rewrite -inner_norm_topologyE.
apply: le_trans h _.
have hj j : `|(f x-f y : TY) j| <= 2^+(2*n+4)*k%:R*NX (x-y).
  rewrite !ffunE.
  exact: (hajlasz_pointwise_inequality hn hp (hajlasz_coordinate_lp j)
    (hajlasz_coordinate_sobolev j) (hx j) (hy j) (hEx j) (hEy j)).
apply: le_trans (ler_sum _ (fun j _ => hj j)) _.
rewrite sumr_const card_ord.
by rewrite -(mulr_natl (2^+(2*n+4)*k%:R*NX (x-y)) m) !mulrA.
Qed.

(** Source for [hajlasz_closed_sets_positive]: Hajłasz (2000), proof
    of Lemma 10, p. 236, and Theorem 12, p. 237, for 0 < n: the sets
    F_i of the blueprint, proof of Theorem 5.2, built from closed
    subsets of the sets G ∩ E_k ∩ B(0,k) given by Federer 2.2.3,
    p. 62. *)
Lemma hajlasz_closed_sets_positive :
  exists F : nat -> set T,
    (forall i, closed (F i)) /\ (forall i, F i `<=` F i.+1) /\
    Leb (~` \bigcup_i F i) = 0 /\
    (forall i, is_metric_lipschitz (F i) (f : T -> TY)).
Proof.
have hG : measure_almost_everywhere Leb G.
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_countable hLeb (D := setT) (countableP _)
      (fun j _ => hajlasz_lp_lebesgue_points (ltW hp)
        (hajlasz_coordinate_lp j)))).
  by move=> x hx j; exact: (hx j Logic.I).
have hEae : measure_almost_everywhere Leb [set x : T | exists k : nat, E k x].
  have h := measure_almost_everywhere_countable hLeb (D := setT : set 'I_m)
    (countableP _) (fun j _ => hajlasz_maximal_finite_ae hp
      (hajlasz_coordinate_gradient_lp j)).
  apply: (measure_almost_everywhere_mono hLeb _ h)=> x hx.
  have hx' j : exists t, Max j t x := hx j Logic.I.
  have [t ht] := choice hx'.
  have hs0 : 0 <= \sum_j `|t j| by rewrite sumr_ge0.
  exists (Num.bound (\sum_j `|t j|))=> j.
  apply: hajlasz_maximal_bound_mono (ht j).
  apply: le_trans (ltW (archi_boundP hs0)).
  apply: le_trans (ler_norm (t j)) _.
  by rewrite (bigD1 j) //= lerDl sumr_ge0.
have hEmono k k' : (k <= k')%N -> E k `<=` E k'.
  move=> hkk' x hx j; apply: hajlasz_maximal_bound_mono (hx j).
  by rewrite ler_nat.
have hEc k : closed (E k).
  have e : E k = \bigcap_(j in setT) [set x : T | Max j k%:R x].
    apply/seteqP; split=> x hx j; first by move=> _; exact: hx j.
    exact: hx j Logic.I.
  rewrite e; apply: closed_bigI=> j _.
  exact: (hajlasz_maximal_closed hp (hajlasz_coordinate_gradient_lp j)
    (t := k%:R)).
pose cb k := [set x : T | `|x-0| <= k%:R].
have hcbk k : compact (cb k) := @euclidean_closed_ball_compact R n 0 k%:R.
have hcbc k : closed (cb k) := compact_closed (@metric_hausdorff R T) (hcbk k).
pose A k := G `&` E k `&` cb k.
have hGm : measure_measurable Leb G.
  have h := measure_measurable_complement (measure_null_measurable hLeb hG).
  by rewrite setCK in h.
have hAm k : measure_measurable Leb (A k).
  apply: (measure_measurable_intersection hLeb); last first.
    exact: euclidean_borel_measurable (closed_borel_set (hcbc k)).
  apply: (measure_measurable_intersection hLeb hGm).
  exact: euclidean_borel_measurable (closed_borel_set (hEc k)).
have hAf k : (Leb (A k) < +oo)%E.
  apply: le_lt_trans (measure_mono hLeb (_ : A k `<=` cb k)) _.
    by move=> x [].
  exact: euclidean_compact_finite (hcbk k).
have hC k : exists C : set T,
    closed C /\ C `<=` A k /\ (Leb (A k `\` C) < ((k.+1%:R)^-1)%:E)%E.
  have hk : 0 < (k.+1%:R : R)^-1 by rewrite invr_gt0 ltr0Sn.
  have h := borel_regular_closed_approximation hLeb
    (euclidean_lebesgue_borel_regular R n) (hAm k) (hAf k).
  exact: h _ hk.
have [C hCk] := choice hC.
pose F i := [set x : T | exists2 k, (k <= i)%N & C k x].
have hFsub i : F i `<=` G `&` E i.
  move=> x [k hki hx].
  have [_ [hCA _]] := hCk k.
  have [[hGx hEx] _] := hCA x hx.
  by split=> //; exact: hEmono hki x hEx.
have hFc i : closed (F i).
  elim: i=> [|i ih].
    have -> : F 0%N = C 0%N.
      apply/seteqP; split=> x; last by move=> hx; exists 0%N.
      by case=> k; rewrite leqn0=> /eqP ->.
    exact: (hCk 0%N).1.
  have -> : F i.+1 = F i `|` C i.+1.
    apply/seteqP; split=> x.
      case=> k; rewrite leq_eqVlt ltnS; case/orP=> [/eqP ->|hk] hx.
        by right.
      by left; exists k.
    case=> [[k hk hx]|hx]; last by exists i.+1.
    by exists k=> //; exact: leqW.
  exact: closedU ih (hCk i.+1).1.
have hFmono i : F i `<=` F i.+1.
  by move=> x [k hk hx]; exists k=> //; exact: leqW.
have hFlip i : is_metric_lipschitz (F i) (f : T -> TY).
  have hM0 : 0 <= m%:R*2^+(2*n+4)*i%:R :> R.
    by rewrite !mulr_ge0 ?exprn_ge0 ?ler0n.
  exists (m%:R*2^+(2*n+4)*i%:R+1); split; first by lra.
  split; first by lra.
  move=> x y hx hy.
  have [hGx hEx] := hFsub i x hx.
  have [hGy hEy] := hFsub i y hy.
  apply: le_trans (hajlasz_coordinates_lipschitz hGx hGy hEx hEy) _.
  rewrite ler_wpM2r ?lerDl //.
  by rewrite inner_metric_distanceE (real_seminorm_nonnegative GX.1).
pose Z j := [set x : T | G x /\ E j x /\ NX x <= j%:R /\ forall i, ~ F i x].
have hZsub j k : (j <= k)%N -> Z j `<=` A k `\` C k.
  move=> hjk x [hGx [hEx [hNx hF]]]; split.
    split; first by split=> //; exact: hEmono hjk x hEx.
    rewrite /cb /= subr0; apply: le_trans hNx _.
    by rewrite ler_nat.
  by move=> hCx; apply: (hF k); exists k.
have hZ j : Leb (Z j) = 0.
  apply/eqP; rewrite eq_le (measure_nonnegative hLeb) andbT.
  apply/lee_addgt0Pr=> e he; rewrite add0e.
  pose k := maxn j (Num.bound e^-1).
  apply: le_trans (measure_mono hLeb (hZsub j k (leq_maxl _ _))) _.
  apply: le_trans (ltW (hCk k).2.2) _.
  rewrite lee_fin invf_ple ?posrE ?ltr0Sn //.
  have hei : 0 <= e^-1 by rewrite invr_ge0 ltW.
  apply: le_trans (ltW (archi_boundP hei)) _.
  by rewrite ler_nat; apply: leq_trans (leq_maxr j _) (leqnSn k).
have hcov : (~` \bigcup_i F i) `<=`
    ((~` G `|` ~` [set x : T | exists k : nat, E k x]) `|`
    \bigcup_(j in setT) Z j).
  move=> x hx.
  case: (pselect (G x))=> hGx; last by left; left.
  case: (pselect (exists k : nat, E k x))=> [[k0 hk0]|hE]; last by left; right.
  right; exists (maxn k0 (Num.bound (NX x)))=> //.
  split=> //; split; first exact: hEmono (leq_maxl _ _) x hk0.
  split; last by move=> i hFi; apply: hx; exists i.
  apply: le_trans (ltW (archi_boundP (real_seminorm_nonnegative GX.1 x))) _.
  by rewrite ler_nat leq_maxr.
exists F; split=> //; split=> //; split=> //.
apply: (measure_null_subset hLeb hcov).
apply: (measure_null_union hLeb).
  exact: (measure_null_union hLeb hG hEae).
exact: (measure_null_countable_union hLeb (countableP _) (fun j _ => hZ j)).
Qed.
End Positive.

(** Source for [hajlasz_theorem_12_closed_sets]: Hajłasz (2000),
    Theorem 12, p. 237, first assertion (“there is a sequence of
    closed sets F_1 ⊆ F_2 ⊆ … such that f|F_i is Lipschitz and
    L^n(R^n ∖ ⋃ F_i) = 0”), from the proof of Lemma 10, p. 236, for
    1 < p < ∞ and an arbitrary representative f; blueprint,
    Theorem 5.2. *)
Theorem hajlasz_theorem_12_closed_sets :
  exists F : nat -> set T,
    (forall i, closed (F i)) /\ (forall i, F i `<=` F i.+1) /\
    Leb (~` \bigcup_i F i) = 0 /\
    (forall i, is_metric_lipschitz (F i) (f : T -> TY)).
Proof.
case: (posnP n)=> [hn0|hn]; last exact: hajlasz_closed_sets_positive hn.
exists (fun _ => setT); split; first by move=> i; exact: closedT.
split=> //; split.
  rewrite (_ : ~` _ = set0); first exact: measure_empty hLeb.
  by apply/seteqP; split=> x // hx; apply: hx; exists 0%N.
move=> i; exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _.
have -> : x = y.
  by apply/ffunP=> -[k hk]; exfalso; move: hk; rewrite hn0.
by rewrite !mdistxx mulr0.
Qed.
End ClosedSets.
