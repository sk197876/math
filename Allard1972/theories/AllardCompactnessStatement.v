(** Allard (1972), 6.4, p. 459; blueprint al:6.4. Suppose U is an open
    subset of R^n, G_1, G_2, … are open subsets of U with U = ⋃_i G_i,
    and M_1, M_2, … are nonnegative real numbers. Then

        IV_k(U) ∩ {V : (‖V‖ + ‖δV‖)(G_i) ≤ M_i for i = 1, 2, …}

    is compact in the weak topology of 2.6(2).

    This file states the theorem as the proposition
    [allard_6_4_statement]; it is proved by another track. A varifold in
    U is a Radon measure on G_k(U) = G_k(R^n) ∩ π^{-1}[U], formalised as
    a measure on the metric subspace of G_k(R^n) over U
    ([allard_local_varifold]). Its weight is ‖V‖(A) = V({(x, S) : x ∈ A})
    and its total first variation ‖δV‖ is [allard_local_total_first_variation]
    (blueprint al:4.2 for M = U). The integral varifolds IV_k(U) of
    blueprint al:3.5 with M = U are defined in
    [is_local_integral_varifold]. As in [set_varifold], v(E) is given by
    Allard's own formula v(E)(A) = H^k(E ∩ {x : (x, Tan^k(H^k⌞E, x)) ∈ A})
    (blueprint rem:3.5). The sequences are indexed from 0.

    Consequence: [allard_6_4_sequential] derives from the statement that
    every sequence in the compact set has a subsequence converging weakly
    to a member of the set. Its proof combines the compactness with the
    metric of blueprint new:weak_metric ([new_weak_metric]) and the
    uniqueness of Radon measures with given integrals (rem:2.6(2)). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability OpenSubspaceMeasure MeasureUP MeasureBasic
  RadonMeasureUP HausdorffMeasure RectifiableSetUP NonnegativeSum CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRadonMeasures AllardWeakTopology AllardWeakMetric AllardLocalVarifolds
  AllardLocalFirstVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardCompactnessStatement.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation HK := (@hausdorff_measure R X k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation KC U := (@compactly_supported_continuous_functions R (L U)).

(** Source for [is_local_integral_varifold]: Allard 3.5, p. 431, with
    M = U; blueprint al:3.5: V ∈ IV_k(U) if V ∈ V_k(U) and there are
    positive integers c_1, c_2, … and H^k measurable sets
    E_1, E_2, … ⊆ U with E_i ∩ K (H^k, k) rectifiable for every compact
    K ⊆ U, such that V(A) = Σ_i c_i v(E_i)(A) for A ⊆ G_k(U). Here
    v(E_i)(A) is the value of [set_varifold] on the image of A in
    G_k(R^n). Definition. *)
Definition is_local_integral_varifold (U : set X) (V : set (L U) -> \bar R) : Prop :=
  @allard_local_varifold R n k U V /\
  exists (c : nat -> nat) (E : nat -> set X),
    [/\ forall i, (0 < c i)%N, forall i, E i `<=` U,
      forall i, measure_measurable HK (E i),
      forall i (K : set X), compact K -> K `<=` U -> is_measure_m_rectifiable HK k (E i `&` K) &
      forall A : set (L U), V A = nonnegative_sum [set: nat]
        (fun i => (((c i)%:R : R)%:E * @set_varifold R n k (E i) (set_val @` A))%E)].

(** Source for [local_varifold_weight]: Allard 3.1, p. 429, with
    M = U; blueprint al:3.1: ‖V‖(A) = V(G_k(U) ∩ {(x, S) : x ∈ A}) for
    A ⊆ U. Definition. *)
Definition local_varifold_weight (U : set X) (V : set (L U) -> \bar R) : set X -> \bar R :=
  varifold_weight (@allard_local_to_ambient R n k U V).

(** Source for [allard_6_4_set]: Allard 6.4, p. 459; blueprint al:6.4:
    the set IV_k(U) ∩ {V : (‖V‖ + ‖δV‖)(G_i) ≤ M_i for i = 1, 2, …},
    as a subset of the varifolds in U with the weak topology of 2.6(2).
    Definition. *)
Definition allard_6_4_set (U : set X) (G : nat -> set X) (M : nat -> R) :
    set (allard_weak_space R (L U)) :=
  [set V | @is_local_integral_varifold U V /\ forall i,
    (@local_varifold_weight U V (G i) + @allard_local_total_first_variation R n k U V (G i)
      <= (M i)%:E)%E].

(** Source for [allard_6_4_statement]: Allard 6.4, p. 459; blueprint
    al:6.4: if U is an open subset of R^n, G_1, G_2, … are open subsets
    of U with U = ⋃_i G_i and M_1, M_2, … are nonnegative real numbers,
    then IV_k(U) ∩ {V : (‖V‖ + ‖δV‖)(G_i) ≤ M_i for i = 1, 2, …} is
    compact. Statement of the theorem (proved by another track). *)
Definition allard_6_4_statement : Prop :=
  forall (U : set X) (G : nat -> set X) (M : nat -> R),
    open U -> (forall i, open (G i)) -> (forall i, G i `<=` U) -> U = \bigcup_i G i ->
    (forall i, 0 <= M i) -> compact (@allard_6_4_set U G M).

(** The subspace of G_k(R^n) over an open set is locally compact. *)
Local Lemma local_bundle_locally_compact (U : set X) :
  open U -> locally_compact [set: L U].
Proof.
move=> open_U.
have open_pre : open (pi @^-1` U).
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) U open_U).
exact: (@pseudometric_open_subspace_locally_compact R GB
  (@grassmann_bundle_locally_compact R n k) (pi @^-1` U) open_pre).
Qed.

(** Source for [allard_6_4_sequential]: Allard 6.4, p. 459, with
    blueprint new:weak_metric: every sequence V_1, V_2, … in
    IV_k(U) ∩ {V : (‖V‖ + ‖δV‖)(G_i) ≤ M_i for i = 1, 2, …} has a
    subsequence converging weakly to a member of this set; by
    2.6(2)(b) the convergence is V_{φ(j)}(f) → V(f) for f ∈ K(G_k(U)).
    Consequence of [allard_6_4_statement]. *)
Theorem allard_6_4_sequential : allard_6_4_statement ->
  forall (U : set X) (G : nat -> set X) (M : nat -> R),
    open U -> (forall i, open (G i)) -> (forall i, G i `<=` U) -> U = \bigcup_i G i ->
    (forall i, 0 <= M i) ->
  forall V_ : nat -> set (L U) -> \bar R, (forall j, @allard_6_4_set U G M (V_ j)) ->
  exists (phi : nat -> nat) (V : set (L U) -> \bar R),
    [/\ forall j, (phi j < phi j.+1)%N, @allard_6_4_set U G M V,
      ((fun j => V_ (phi j)) : nat -> allard_weak_space R (L U)) @ \oo -->
        (V : allard_weak_space R (L U)) &
      forall f, KC U f -> (fun j => radon_value (V_ (phi j)) f) @ \oo --> radon_value V f].
Proof.
move=> statement U G M open_U open_G sub_G cover_G M_ge0 V_ members.
have compact_set := statement U G M open_U open_G sub_G cover_G M_ge0.
have locally_compact_L := local_bundle_locally_compact open_U.
have [Q [countable_Q dense_Q]] :=
  @metric_subset_separable R GB (pi @^-1` U) (@grassmann_bundle_separable R n k).
have [l [D [d [DK Dl l01 approx Dd]]]] :=
  @new_countable_dense_enumeration R (L U) Q countable_Q dense_Q locally_compact_L.
pose GL := [set W : set (L U) | exists i, W = set_val @^-1` (pi @^-1` G i)].
pose B (W : set (L U)) : R :=
  match pselect (exists i, W = set_val @^-1` (pi @^-1` G i)) with
  | left h => M (projT1 (cid h))
  | right _ => 0
  end.
have open_GL W : GL W -> open W.
  move=> [i ->].
  have open_pre : open (pi @^-1` G i).
    exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) _ (open_G i)).
  exact: ((continuousP _).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U)) _ open_pre).
have cover_GL : [set: L U] `<=` \bigcup_(W in GL) W.
  move=> w _.
  have : (\bigcup_i G i) (set_val w).1 by rewrite -cover_G; exact: set_valP w.
  move=> [i _ Gi].
  by exists (set_val @^-1` (pi @^-1` G i)); [exists i|].
have B_ge0 W : GL W -> 0 <= B W.
  by move=> _; rewrite /B; case: pselect=> [h|_] //; exact: M_ge0.
pose MS := [set nu : set (L U) -> \bar R | is_allard_radon_measure nu /\
  forall W, GL W -> (nu W <= (B W)%:E)%E].
have weight_bound V : @allard_6_4_set U G M V -> forall i,
    (V (set_val @^-1` (pi @^-1` G i)) <= (M i)%:E)%E.
  move=> [[[measure_V radon_V] _] bounds] i.
  apply: le_trans (bounds i).
  rewrite -[X in (X <= _)%E]adde0; apply: leeD.
    by rewrite /local_varifold_weight varifold_weightE.
  exact: (measure_nonnegative
    (allard_local_total_first_variation_is_measure (conj measure_V radon_V)) (G i)).
have in_MS V : @allard_6_4_set U G M V -> MS V.
  move=> V_set; have [[[measure_V radon_V] _] _] := V_set; split.
    exact: allard_2_6_2_federer_to_allard.
  move=> W [i ->]; rewrite /B; case: pselect=> [h|]; last by case; exists i.
  by case: (cid h)=> j /= ->; exact: weight_bound.
have [_ _ _ subsequence] := @new_weak_metric R (L U) Q countable_Q dense_Q locally_compact_L
  l D d DK Dl l01 approx Dd GL B MS open_GL cover_GL B_ge0 erefl.
have [phi [mu [increasing MS_mu converges]]] := subsequence V_ (fun j => in_MS _ (members j)).
pose F := ((fun j => V_ (phi j)) : nat -> allard_weak_space R (L U)) @ \oo.
have proper_F : ProperFilter F by exact: fmap_proper_filter.
have F_set : F (@allard_6_4_set U G M).
  by apply: (@filterE _ \oo)=> j; exact: members (phi j).
have [W [W_set cluster_W]] := compact_set F proper_F F_set.
have [[[measure_W radon_W] _] _] := W_set.
have [measure_mu radon_mu] :=
  @allard_2_6_2_allard_to_federer R (L U) Q mu countable_Q dense_Q locally_compact_L MS_mu.1.
have values f : KC U f -> radon_value mu f = radon_value W f.
  move=> Kf; apply/eqP; rewrite -subr_eq0 -normr_eq0; apply/eqP.
  apply/le_anti/andP; split; last exact: normr_ge0.
  rewrite leNgt; apply/negP=> positive.
  pose e := `|radon_value mu f - radon_value W f| / 2.
  have e_gt0 : 0 < e by rewrite divr_gt0.
  have near_mu := (@allard_weak_cvg R (L U) F mu proper_F).1 converges f Kf.
  have F_ball : \forall nu \near F, `|radon_value mu f - radon_value nu f| < e.
    by move: near_mu=> /(@cvgrPdist_lt R R^o)/(_ e e_gt0).
  have W_ball : \forall nu \near (W : allard_weak_space R (L U)),
      `|radon_value W f - radon_value nu f| < e.
    move: (@allard_weak_evaluation_continuous R (L U) f Kf W).
    by move=> /(@cvgrPdist_lt R R^o)/(_ e e_gt0).
  have [nu [nu_mu nu_W]] := cluster_W _ _ F_ball W_ball.
  have triangle := ler_distD (radon_value nu f) (radon_value mu f) (radon_value W f).
  move: triangle; rewrite (distrC (radon_value nu f)).
  have sum_lt := ltrD nu_mu nu_W.
  rewrite /e -splitr in sum_lt.
  by move=> triangle; move: (le_lt_trans triangle sum_lt); rewrite ltxx.
have mu_W : mu = W := radon_value_unique measure_mu radon_mu measure_W radon_W values.
exists phi, mu; split=> //; first by rewrite mu_W.
by move=> f Kf; exact: (@allard_weak_cvg R (L U) F mu proper_F).1 converges f Kf.
Qed.

End AllardCompactnessStatement.
