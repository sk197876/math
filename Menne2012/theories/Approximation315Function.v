(** Menne (2010), proof of Lemma 3.15(1)(2), p. 392: the set Y, the
    function f : Y → Q_Q(R^m) and the Lipschitz bound; Menne (2012), 3.14
    and 5.7, p. 28: X_1 and the requirement on f.

    For a ∈ R^{n+m} and 0 < r < ∞, Y is the set of y ∈ B̄_r(π(a)) with
    Σ_{x ∈ A(y)} θ^n(μ, x) = Q and θ^n(μ, x) ∈ N ∪ {0} for x ∈ A(y), where
    A(y) = A ∩ π^{-1}{y} ([menne_3_15_Y]); for a = 0 it is X_1 of Menne
    (2012) ([menne_3_15_Y_X1]). For y ∈ Y the set of x ∈ A(y) with
    θ^n(μ, x) > 0 is finite and the densities there add up to Q
    ([menne_3_15_Y_finite]). The value f(y) = σ_#(Σ_{x ∈ A(y)} θ^n(μ, x)[[x]])
    is built from the list of atoms σ(x), each repeated θ^n(μ, x) times
    ([menne_3_15_atoms], [menne_3_15_f]); off Y, f takes the value Q[[0]],
    which plays no role. As σ is injective on A(y) ([menne_fibre_injective]),
    θ^0(‖f(y)‖, σ(x)) = θ^n(μ, x) for x ∈ A(y) ([menne_3_15_f_at]); this is the
    requirement of Menne (2012) ([menne_3_15_f_requirement]) and gives the
    fibre assertions of 3.15(2) ([menne_3_15_2_fibres]).

    The Lipschitz bound G(f(y_2), f(y_1)) ≤ Q^{1/2}(s^{-2} − 1)^{1/2}|y_2 − y_1|
    ([menne_3_15_f_lipschitz]) follows, as in the paper, from 2.14 and the
    counting assertion of the paper. Both enter as hypotheses: 2.14 as
    [menne_2_14_statement] (Hall's theorem; no proof yet), the counting
    assertion as the property proved in [menne_3_15_counting]. The number
    (s^{-2} − 1)^{1/2} is written κ with s^2(1 + κ^2) = 1. Part (1) of 3.15
    follows ([menne_3_15_1]) when Q^{1/2} κ ≤ L, a condition of the choice
    of constants. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  cardinality reals constructive_ereal topology archimedean.
From mathcomp Require Import lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  LipschitzUP LipschitzConstant
  InnerNormInequalities Hom HomInner MetricSubsetBackground MetricClosedBalls CoveringFamilyUP
  MeasureUP MeasureBasic MeasureSupport MetricDensities PositiveRadiusLimits ExtendedRealBounds
  PartialFunctionUP NonnegativeSum NonnegativeSumSupport NonnegativeSumRestriction
  NonnegativeSumProduct WeightedCountingMeasure EuclideanBallVolume.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric MultiplePointMass MultilayerStatements
  ApproximationStatement HallMatchingStatement.
From Menne2012 Require Import ProjectionPairGeometry Lemma57Statement Approximation315Height.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section LeastLipschitz.
Variables (R : realType) (T U : metricType R).

(** Source for [menne_least_lipschitz_of_bound]: Federer 2.2.7, p. 64: a
    Lipschitz bound c ≥ 0 bounds the least Lipschitz constant. Supporting
    lemma. *)
Lemma menne_least_lipschitz_of_bound (Y : set T) (f : T -> U) (c : R) :
  0 <= c -> (forall y1 y2, Y y1 -> Y y2 -> mdist (f y1) (f y2) <= c * mdist y1 y2) ->
  exists Lf, is_least_metric_lipschitz_constant Y f Lf /\ Lf <= c.
Proof.
move=> c0 bound.
have lip : is_metric_lipschitz Y f.
  exists (c + 1); split; first by rewrite ltr_wpDl.
  split; first by rewrite addr_ge0.
  move=> y1 y2 h1 h2; apply: le_trans (bound y1 y2 h1 h2) _.
  by rewrite ler_wpM2r ?mdist_ge0 // lerDl.
exists (metric_lipschitz_constant lip); split; first exact: metric_lipschitz_constant_specification.
by apply: (least_metric_lipschitz_minimal (metric_lipschitz_constant_specification lip)).
Qed.

End LeastLipschitz.

Section ApproximationFunction.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm P).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation QQ := (menne_multiple_point_space Xm).

Variables (mu : set X -> \bar R) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Variables (A : set X) (Q : nat).
Local Notation upper := (upper_metric_density n mu).
Local Notation fibre y := (menne2012_fibre pi A y).

(** Source for [menne_3_15_Y]: Menne (2010), proof of Lemma 3.15(1)(2),
    p. 392: Y is the set of y ∈ B̄_r(π(a)) with Σ_{x ∈ A(y)} θ^n(μ, x) = Q
    and θ^n(μ, x) ∈ N_0 for x ∈ A(y) (a = 0, r = 1 in the paper).
    Definition. *)
Definition menne_3_15_Y (a : X) (r : R) : set Xn :=
  [set y | metric_closed_ball (pi a : Xn) r y /\
    nonnegative_sum (fibre y) upper = (Q%:R)%:E /\
    forall x, fibre y x -> menne2012_natural_density mu x].

(** Source for [menne_3_15_positive_fibre]: the points x ∈ A(y) with
    θ^{*n}(μ, x) > 0. Definition. *)
Definition menne_3_15_positive_fibre (y : Xn) : set X :=
  [set x | fibre y x /\ (0 < upper x)%E].

(** Source for [menne_3_15_theta]: θ^n(μ, x) as a natural number where it
    is one. Definition. *)
Definition menne_3_15_theta (x : X) : nat := Num.truncn (fine (upper x)).

(** Source for [menne_3_15_atoms]: the atoms σ(x), x ∈ A(y), each repeated
    θ^n(μ, x) times. Definition. *)
Definition menne_3_15_atoms (y : Xn) : seq Xm :=
  flatten [seq nseq (menne_3_15_theta x) (sigma x : Xm) |
    x <- fset_set (menne_3_15_positive_fibre y)].

(** Source for [menne_3_15_f]: Menne (2010), proof of Lemma 3.15(1)(2),
    p. 392: f(y) = σ_#(Σ_{x ∈ A(y)} θ^n(μ, x)[[x]]) for y ∈ Y. Definition. *)
Definition menne_3_15_f (y : R_n R n) : QQ Q :=
  if insub (menne_3_15_atoms y) is Some t then menne_qpoint_of_tuple t
  else menne_repeated_point Q (0 : Xm).

(** Source for [menne_3_15_theta_natural]: if θ^n(μ, x) ∈ N_0, it equals
    [menne_3_15_theta] x. Supporting lemma. *)
Lemma menne_3_15_theta_natural (x : X) :
  menne2012_natural_density mu x ->
  upper x = ((menne_3_15_theta x)%:R)%:E /\
    partial_function_graph (metric_density n mu) x ((menne_3_15_theta x)%:R)%:E.
Proof.
move=> [j hj]; have [hu _] := hj.
by rewrite /menne_3_15_theta hu /= natrK.
Qed.

(** Source for [menne_3_15_Y_theta]: the densities on A(y), y ∈ Y, are
    natural numbers. Supporting lemma. *)
Lemma menne_3_15_Y_theta (a : X) (r : R) (y : Xn) (x : X) :
  menne_3_15_Y a r y -> fibre y x ->
  upper x = ((menne_3_15_theta x)%:R)%:E /\
    partial_function_graph (metric_density n mu) x ((menne_3_15_theta x)%:R)%:E.
Proof. by move=> [_ [_ nat_y]] hx; exact/menne_3_15_theta_natural/nat_y. Qed.

(** Source for [menne_3_15_Y_finite]: for y ∈ Y, finitely many x ∈ A(y)
    have θ^n(μ, x) > 0, and their densities add up to Q. Supporting lemma. *)
Lemma menne_3_15_Y_finite (a : X) (r : R) (y : Xn) :
  menne_3_15_Y a r y ->
  finite_set (menne_3_15_positive_fibre y) /\
  (\sum_(x <- fset_set (menne_3_15_positive_fibre y)) menne_3_15_theta x)%N = Q.
Proof.
move=> Yy; have [_ [sum_y nat_y]] := Yy.
have theta1 x : menne_3_15_positive_fibre y x -> (1 <= menne_3_15_theta x)%N.
  move=> [hx pos]; have [hu _] := menne_3_15_Y_theta Yy hx.
  by move: pos; rewrite hu lte_fin ltr0n.
have finite_P : finite_set (menne_3_15_positive_fibre y).
  apply: contrapT=> /(infinite_set_fset Q.+1) [F sub_F card_F].
  have : ((#|` F|)%:R%:E <= nonnegative_sum (fibre y) upper)%E.
    apply: le_trans (nonnegative_sum_upper _ (fun x hx => (sub_F x hx).1)).
    rewrite -sum1_size natr_sum -sumEFin !big_seq; apply: lee_sum=> x hx.
    have [hu _] := menne_3_15_Y_theta Yy (sub_F x hx).1.
    by rewrite hu lee_fin ler_nat; exact: theta1 (sub_F x hx).
  rewrite sum_y lee_fin ler_nat leqNgt => /negP; apply.
  exact: leq_trans card_F.
split=> //.
have pos0 x : fibre y x -> (0 <= upper x)%E.
  by move=> hx; rewrite (menne_3_15_Y_theta Yy hx).1 lee_fin ler0n.
move: sum_y; rewrite (nonnegative_sum_split (menne_3_15_positive_fibre y) pos0).
rewrite (@nonnegative_sum_zero _ _ (fibre y `\` _)) ?adde0; last first.
  move=> x [hx not_pos]; apply/eqP; rewrite eq_le pos0 // andbT leNgt; apply/negP=> pos.
  exact: not_pos.
have -> : fibre y `&` menne_3_15_positive_fibre y = menne_3_15_positive_fibre y.
  by apply/seteqP; split=> [x [] | x hx] //; split=> //; exact: hx.1.
rewrite -[X in nonnegative_sum X _](fset_setK finite_P) nonnegative_sum_finite; last first.
  by move=> x; rewrite in_fset_set // => /set_mem [hx _]; exact: pos0.
rewrite big_seq (eq_bigr (fun x => ((menne_3_15_theta x)%:R)%:E)); last first.
  by move=> x; rewrite in_fset_set // => /set_mem [hx _]; exact: (menne_3_15_Y_theta Yy hx).1.
rewrite -big_seq sumEFin -natr_sum => /eqP; rewrite eqe eqr_nat => /eqP.
by [].
Qed.

Variable T : G.
Hypothesis projections : menne_3_14_projections T pi sigma.

(** Source for [menne_fibre_injective]: Menne (2010), 3.14: x is determined
    by π(x) and σ(x). Supporting lemma. *)
Lemma menne_fibre_injective (x1 x2 : X) : pi x1 = pi x2 -> sigma x1 = sigma x2 -> x1 = x2.
Proof.
move=> hp hs; have [_ _ hz] := menne_projection_norms projections (x1 - x2).
rewrite !linearB /= hp hs !subrr !inner_norm0 expr0n /= addr0 in hz.
by apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 P) -sqrf_eq0 hz.
Qed.

(** Source for [menne_3_15_atoms_size]: there are Q atoms. Supporting
    lemma. *)
Lemma menne_3_15_atoms_size (a : X) (r : R) (y : Xn) :
  menne_3_15_Y a r y -> size (menne_3_15_atoms y) = Q.
Proof.
move=> Yy; have [_ sum_theta] := menne_3_15_Y_finite Yy.
rewrite /menne_3_15_atoms size_flatten /shape -map_comp sumnE big_map -[RHS]sum_theta.
by apply: eq_bigr=> x _; rewrite /= size_nseq.
Qed.

(** Source for [menne_3_15_f_multiplicity]: the multiplicity of f(y) at v
    is Σ θ^n(μ, x) over the x ∈ A(y) with θ^n(μ, x) > 0 and σ(x) = v.
    Supporting lemma. *)
Lemma menne_3_15_f_multiplicity (a : X) (r : R) (y : Xn) (v : Xm) :
  menne_3_15_Y a r y ->
  menne_multiplicity (menne_3_15_f y) v =
    (\sum_(x <- fset_set (menne_3_15_positive_fibre y)) (sigma x == v) * menne_3_15_theta x)%N.
Proof.
move=> Yy; rewrite /menne_3_15_f; case: insubP=> [t _ t_val | ]; last first.
  by rewrite (menne_3_15_atoms_size Yy) eqxx.
rewrite /menne_multiplicity /= /menne_atom_count.
have -> : count_mem v t = count_mem v (menne_3_15_atoms y) by rewrite -t_val.
rewrite /menne_3_15_atoms count_flatten sumnE.
by rewrite !big_map; apply: eq_bigr=> x _; rewrite count_nseq.
Qed.

(** Source for [menne_3_15_f_at]: θ^0(‖f(y)‖, σ(x)) = θ^n(μ, x) for y ∈ Y
    and x ∈ A(y). Supporting lemma. *)
Lemma menne_3_15_f_at (a : X) (r : R) (y : Xn) (x : X) :
  menne_3_15_Y a r y -> fibre y x ->
  menne_multiplicity (menne_3_15_f y) (sigma x) = menne_3_15_theta x.
Proof.
move=> Yy hx; rewrite (menne_3_15_f_multiplicity _ Yy).
have [finite_P _] := menne_3_15_Y_finite Yy.
have [hu _] := menne_3_15_Y_theta Yy hx.
have other x' : x' \in fset_set (menne_3_15_positive_fibre y) -> x' != x ->
    (sigma x' == sigma x) = false.
  rewrite in_fset_set // => /set_mem [hx' _] neq; apply/negP=> /eqP hs.
  by move/eqP: neq; apply; apply: menne_fibre_injective hs; rewrite hx'.2 hx.2.
have [pos | not_pos] := boolP (0 < upper x)%E.
  have mem_x : x \in fset_set (menne_3_15_positive_fibre y).
    by rewrite in_fset_set //; apply/mem_set.
  rewrite (bigD1_seq x) ?fset_uniq //= eqxx mul1n big1_seq ?addn0 //.
  by move=> x' /andP [neq mem_x']; rewrite other.
have theta0 : menne_3_15_theta x = 0%N.
  by apply/eqP; move: not_pos; rewrite hu lte_fin ltr0n lt0n negbK.
rewrite theta0 big1_seq // => x' mem_x'.
have [x_eq | neq] := eqVneq x' x.
  by move: mem_x'; rewrite x_eq in_fset_set // => /set_mem [_ pos]; move: not_pos; rewrite pos.
by rewrite other.
Qed.

(** Source for [menne_3_15_f_off]: f(y) has no atom off σ[A(y)]. Supporting
    lemma. *)
Lemma menne_3_15_f_off (a : X) (r : R) (y : Xn) (v : Xm) :
  menne_3_15_Y a r y -> (forall x, fibre y x -> sigma x <> v) ->
  menne_multiplicity (menne_3_15_f y) v = 0%N.
Proof.
move=> Yy off; rewrite (menne_3_15_f_multiplicity _ Yy).
have [finite_P _] := menne_3_15_Y_finite Yy.
rewrite big1_seq // => x mem_x; move: (mem_x); rewrite in_fset_set // => /set_mem [hx _].
by case: eqP=> // hs; exfalso; exact: off x hx hs.
Qed.

(** Source for [menne_3_15_f_support]: spt f(y) ⊆ σ[A(y)]. Supporting
    lemma. *)
Lemma menne_3_15_f_support (a : X) (r : R) (y : Xn) (v : Xm) :
  menne_3_15_Y a r y -> menne_qpoint_support (menne_3_15_f y) v ->
  exists2 x, A x /\ pi x = y & sigma x = v.
Proof.
move=> Yy; rewrite /menne_qpoint_support /= => pos; apply: contrapT=> none.
move: pos; rewrite (menne_3_15_f_off Yy) // => x hx hs; apply: none; by exists x.
Qed.

(** Source for [menne_3_15_f_mass]: Menne (2010), Lemma 3.15(2), p. 390:
    ‖f(y)‖ = σ_#(θ^n(μ, ·) H^0 ⌞ A(y)) for y ∈ Y. Proof step. *)
Lemma menne_3_15_f_mass (a : X) (r : R) (y : Xn) (S : set Xm) :
  menne_3_15_Y a r y ->
  menne_multiple_point_mass R (menne_3_15_f y) S =
    nonnegative_sum [set x | A x /\ pi x = y /\ S (sigma x)] upper.
Proof.
move=> Yy; rewrite /menne_multiple_point_mass weighted_counting_measure_sum.
set w := fun v => ((menne_multiplicity (menne_3_15_f y) v)%:R)%:E.
have w0 v : S v -> (0 <= w v)%E by move=> _; rewrite lee_fin ler0n.
rewrite (nonnegative_sum_split (sigma @` fibre y) w0).
rewrite (@nonnegative_sum_zero _ _ (S `\` _)) ?adde0; last first.
  move=> v [_ off]; rewrite /w (menne_3_15_f_off Yy) // => x hx hs; apply: off.
  by exists x.
have -> : S `&` (sigma @` fibre y) = sigma @` [set x | A x /\ pi x = y /\ S (sigma x)].
  apply/seteqP; split=> [v [Sv [x hx hs]] | v [x [Ax [px Sx]] <-]].
    by exists x=> //; case: hx=> Ax px; split=> //; split=> //; rewrite hs.
  by split=> //; exists x.
rewrite nonnegative_sum_injective_image; last 2 first.
- move=> x1 x2 [_ [p1 _]] [_ [p2 _]] hs; apply: menne_fibre_injective hs.
  by rewrite p1 p2.
- by move=> x _; rewrite lee_fin ler0n.
apply: nonnegative_sum_ext=> x [Ax [px _]].
have hx : fibre y x by [].
by rewrite /w (menne_3_15_f_at Yy hx) (menne_3_15_Y_theta Yy hx).1.
Qed.

(** Source for [menne_3_15_Y_X1]: Menne (2012), Lemma 3.14, p. 16: for
    a = 0, Y is X_1. Supporting lemma. *)
Lemma menne_3_15_Y_X1 (r : R) : menne_3_15_Y 0 r = menne2012_X1 mu pi A r Q.
Proof. by rewrite /menne_3_15_Y linear0. Qed.

(** Source for [menne_3_15_f_requirement]: Menne (2012), 3.14 and 5.7,
    p. 28: f satisfies Θ^m(‖V‖, z) = Θ^0(‖f(x)‖, q(z)) for x ∈ X_1 and
    z ∈ A(x). Proof step. *)
Lemma menne_3_15_f_requirement (r : R) :
  menne2012_f_requirement mu pi sigma A r menne_3_15_f.
Proof.
move=> y x; rewrite -menne_3_15_Y_X1 => Yy hx.
by rewrite (menne_3_15_f_at Yy hx); exact: (menne_3_15_Y_theta Yy hx).2.
Qed.

(** Source for [menne_3_15_far_flat]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: if |σ(z)| ≥ d > κ|π(z)| then |T(z)| ≤ s|z|, by
    [menne_cone_sigma_bound]. Supporting lemma. *)
Lemma menne_3_15_far_flat (s kappa d : R) (y1 y2 : Xn) (z : E) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 -> kappa * mdist y1 y2 < d ->
  d <= Nm (sigma z) -> Nn (pi z) = mdist y1 y2 ->
  N ((set_val T : Hom E E) z) <= s * N z.
Proof.
move=> s0 kappa0 s_kappa d_gt far pz; rewrite leNgt; apply/negP=> cone.
have := menne_cone_sigma_bound projections s0 kappa0 s_kappa cone.
by rewrite pz; lra.
Qed.

(** Source for [menne_3_15_f_lipschitz]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: “One infers from the assertion of the preceding
    paragraph and 2.14 G(f(y_2), f(y_1)) ≤ Q^{1/2}(s^{-2} − 1)^{1/2}|y_2 − y_1|
    for y_1, y_2 ∈ Y.” For d > κ|y_2 − y_1| and X ⊆ spt f(y_1), the counting
    assertion is applied to the points of A(y_1) over X and of A(y_2) over
    spt f(y_2) ∖ ⋃_{x ∈ X} B_d(x). Proof step. *)
Lemma menne_3_15_f_lipschitz (s kappa : R) (a : X) (r : R) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  menne_2_14_statement R -> (0 < m)%N -> (0 < Q)%N ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 ->
      N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1)) ->
    (nonnegative_sum Xs upper <= (Q%:R)%:E)%E) ->
  forall y1 y2, menne_3_15_Y a r y1 -> menne_3_15_Y a r y2 ->
    mdist (menne_3_15_f y1) (menne_3_15_f y2) <= Num.sqrt Q%:R * kappa * mdist y1 y2.
Proof.
move=> s0 kappa0 s_kappa hall m0 Q0 counting y1 y2 Y1 Y2.
have sqrtQ : 0 < Num.sqrt Q%:R :> R by rewrite sqrtr_gt0 ltr0n.
have strict d : kappa * mdist y1 y2 < d ->
    mdist (menne_3_15_f y1) (menne_3_15_f y2) < Num.sqrt Q%:R * d.
  move=> d_gt; have d0 : 0 < d.
    by apply: le_lt_trans d_gt; rewrite mulr_ge0 // mdist_ge0.
  apply: hall=> // Xs _.
  set Yset := menne_qpoint_support (menne_3_15_f y2) `\` \bigcup_(v in Xs) metric_open_ball v d.
  pose D1 := [set x | A x /\ pi x = y1 /\ Xs (sigma x)].
  pose D2 := [set x | A x /\ pi x = y2 /\ Yset (sigma x)].
  have mass S y : menne_3_15_Y a r y ->
      nonnegative_sum S (fun v => ((menne_multiplicity (menne_3_15_f y) v)%:R : R)%:E) =
        nonnegative_sum [set x | A x /\ pi x = y /\ S (sigma x)] upper.
    move=> Yy; rewrite -(menne_3_15_f_mass _ Yy).
    by rewrite /menne_multiple_point_mass weighted_counting_measure_sum.
  rewrite (mass _ _ Y1) (mass _ _ Y2) -/D1 -/D2.
  have disjoint x : D1 x -> ~ D2 x.
    move=> [_ [_ X1]] [_ [_ [_ notin]]]; apply: notin; exists (sigma x)=> //.
    by rewrite /metric_open_ball /= mdistxx.
  have upper0 x : (D1 `|` D2) x -> (0 <= upper x)%E.
    move=> [[Ax [px _]] | [Ax [px _]]].
      by rewrite (menne_3_15_Y_theta Y1 (conj Ax px)).1 lee_fin ler0n.
    by rewrite (menne_3_15_Y_theta Y2 (conj Ax px)).1 lee_fin ler0n.
  rewrite [X in (_ <= X)%E]/= (_ : (_ + _)%E = nonnegative_sum (D1 `|` D2) upper).
    apply: counting.
    - by move=> x [[Ax _] | [Ax _]].
    - move=> x [[Ax [px _]] | [Ax [px _]]].
        by have [_ [_ nat1]] := Y1; exact: nat1 x (conj Ax px).
      by have [_ [_ nat2]] := Y2; exact: nat2 x (conj Ax px).
    - have same x1 x2 : pi x1 = pi x2 -> N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1).
        move=> p12; have [hT _ _] := menne_projection_norms projections (x2 - x1).
        rewrite hT linearB /= p12 subrr inner_norm0.
        by apply: mulr_ge0; [exact: ltW | exact: inner_norm_nonnegative].
      have dist12 : mdist y1 y2 = Nn (y1 - y2) by rewrite inner_metric_distanceE.
      move=> x1 x2 [[_ [p1 X1]] | [_ [p1 [_ Y1']]]] [[_ [p2 X2]] | [_ [p2 [_ Y2']]]].
      + by apply: same; rewrite p1 p2.
      + apply: (menne_3_15_far_flat s0 kappa0 s_kappa d_gt).
          rewrite leNgt linearB; apply/negP=> close; apply: Y2'; exists (sigma x1)=> //.
          by rewrite /metric_open_ball /= inner_metric_distanceE -inner_normN opprB.
        by rewrite linearB /= p1 p2 dist12 -inner_normN opprB.
      + apply: (menne_3_15_far_flat s0 kappa0 s_kappa d_gt).
          by rewrite leNgt linearB; apply/negP=> close; apply: Y1'; exists (sigma x2).
        by rewrite linearB /= p1 p2 dist12.
      + by apply: same; rewrite p1 p2.
  rewrite (nonnegative_sum_split D1 upper0).
  have -> : (D1 `|` D2) `&` D1 = D1 by apply/seteqP; split=> [x [] | x hx] //; split=> //; left.
  have -> : (D1 `|` D2) `\` D1 = D2.
    apply/seteqP; split=> x.
      by move=> [[h1 | h2] not1] //; exfalso; exact: not1 h1.
    by move=> hx; split; [right | move=> h1; exact: disjoint h1 hx].
  by [].
rewrite leNgt; apply/negP=> big.
set g := mdist (menne_3_15_f y1) (menne_3_15_f y2) in big *.
have hd : kappa * mdist y1 y2 < g / Num.sqrt Q%:R by rewrite ltr_pdivlMr // mulrC mulrA.
by have := strict _ hd; rewrite mulrC divfK ?gt_eqF // ltxx.
Qed.

(** Source for [menne_3_15_1]: Menne (2010), Lemma 3.15(1), p. 390:
    Y ⊆ B̄_r(π(a)) and Lip f ≤ L, under Q^{1/2} κ ≤ L. Proof step. *)
Lemma menne_3_15_1 (s kappa L : R) (a : X) (r : R) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 -> Num.sqrt Q%:R * kappa <= L ->
  menne_2_14_statement R -> (0 < m)%N -> (0 < Q)%N ->
  (forall Xs : set X, Xs `<=` A -> (forall x, Xs x -> menne2012_natural_density mu x) ->
    (forall x1 x2, Xs x1 -> Xs x2 ->
      N ((set_val T : Hom E E) (x2 - x1)) <= s * N (x2 - x1)) ->
    (nonnegative_sum Xs upper <= (Q%:R)%:E)%E) ->
  exists Lf : R, [/\ menne_3_15_Y a r `<=` metric_closed_ball (pi a : Xn) r,
    is_least_metric_lipschitz_constant (menne_3_15_Y a r) menne_3_15_f Lf & Lf <= L].
Proof.
move=> s0 kappa0 s_kappa kappa_L hall m0 Q0 counting.
have c0 : 0 <= Num.sqrt Q%:R * kappa by rewrite mulr_ge0 // sqrtr_ge0.
have [Lf [least Lf_le]] := menne_least_lipschitz_of_bound c0
  (menne_3_15_f_lipschitz s0 kappa0 s_kappa hall m0 Q0 counting (a := a) (r := r)).
exists Lf; split=> //; [by move=> y [] | exact: le_trans Lf_le kappa_L].
Qed.

(** Source for [menne_3_15_2_fibres]: Menne (2010), Lemma 3.15(2), p. 390,
    the assertions for y ∈ Y: spt f(y) ⊆ σ[A(y)], θ^n(μ, x) exists for
    x ∈ A(y), and ‖f(y)‖ = σ_#(θ^n(μ, ·) H^0 ⌞ A(y)). Proof step. *)
Lemma menne_3_15_2_fibres (a : X) (r : R) (y : Xn) :
  menne_3_15_Y a r y ->
  [/\ forall v, menne_qpoint_support (menne_3_15_f y) v -> exists2 x, A x /\ pi x = y & sigma x = v,
    forall x, A x -> pi x = y -> exists t, partial_function_graph (metric_density n mu) x t &
    forall S : set Xm, menne_multiple_point_mass R (menne_3_15_f y) S =
      nonnegative_sum [set x | A x /\ pi x = y /\ S (sigma x)] upper].
Proof.
move=> Yy; split.
- by move=> v; exact: menne_3_15_f_support Yy.
- move=> x Ax px; exists ((menne_3_15_theta x)%:R)%:E.
  exact: (menne_3_15_Y_theta Yy (conj Ax px)).2.
- by move=> S; exact: menne_3_15_f_mass Yy.
Qed.

End ApproximationFunction.
