(** MK2, Lemma 8.2, the Lipschitz bound Lip f ≤ L, pp. 33–35; proof on
    p. 35. Choose ε ≤ 1 by Menne (2012), Lemma 5.7, with
    δ_1 = ⋯ = δ_5 = δ, with m and n − m for m and n − m, and with γ in
    place of the parameter defining B. The restriction
    V' = V⌞(U_0 × G(n, m)) ∈ IV_m(U_0) has the same B, A, X and f as V
    (Section8LemmaSetting.v), X is the set X_1 of 5.7, and 5.7(4) gives
    Lip f ≤ L.

    Lemma 5.7 enters through its exact statement
    [menne2012_5_7_statement] (Menne2012/theories/Lemma57Statement.v),
    which is a hypothesis of [mk2_8_2_lipschitz_of]. Representation as in
    Section8LemmaSetting.v; Lip f ≤ L is the Lipschitz inequality with
    constant L on X, as in 5.7(4). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricDensities PartialFunctionUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MatchingMetric MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import Section8LemmaSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzBound.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (m + k))).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation QQ Q := (menne_multiple_point_space Xk Q).

(** Source for [mk2_8_2_menne_epsilon]: Menne (2012), Lemma 5.7,
    pp. 27–28: the property of ε asserted by 5.7(1)–(7) for n = m + k,
    the given m and k, Q, L, M, and δ_1 = ⋯ = δ_4 = δ. Definition. *)
Definition mk2_8_2_menne_epsilon (Q : nat) (L M delta epsilon : R) : Prop :=
  0 < epsilon /\
  forall (r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek)
      (V : set (Loc (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
      (gamma : R) (f : Em -> QQ Q),
    menne2012_5_7_hypotheses (m + k) Q M delta delta delta delta epsilon p q V gamma ->
    menne2012_f_requirement (local_varifold_weight V) p q
      (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
        (@allard_local_total_first_variation R (m + k) m
          (menne_ball_union (menne_cylinder T 0 r h) (2 * r)) V)
        (menne_local_tilt T V) (menne_cylinder T 0 r h) r gamma) r f ->
    menne2012_5_7_conclusion L delta p q V gamma f.

(** Source for [mk2_8_2_epsilon_choice]: MK2, proof of the Lipschitz
    bound, p. 35: "Choose ε ≤ 1 by [Menne 2012, Lemma 5.7] with
    δ_1 = ⋯ = δ_5 = δ". Proof step. *)
Lemma mk2_8_2_epsilon_choice (Q : nat) (L M delta : R) :
  menne2012_5_7_statement R -> (0 < m + k)%N -> (0 < Q)%N -> 0 < L -> 1 <= M ->
  0 < delta <= 1 ->
  exists2 epsilon, epsilon <= 1 & mk2_8_2_menne_epsilon Q L M delta epsilon.
Proof.
move=> statement n_pos Q_pos L_pos M_ge1 delta_range.
have [epsilon [epsilon_pos choice]] := statement (m + k)%N Q L M delta delta delta delta delta
  n_pos Q_pos L_pos M_ge1 delta_range delta_range delta_range delta_range delta_range.
exists (Num.min epsilon 1); first by rewrite ge_min lexx orbT.
split; first by rewrite lt_min epsilon_pos ltr01.
move=> r h T p q V gamma f hypotheses requirement.
apply: choice=> //.
move: hypotheses=> [data projections varifold masses /andP [gamma_pos gamma_le]].
split=> //; rewrite gamma_pos /=.
by apply: le_trans gamma_le _; rewrite ge_min lexx.
Qed.

Section Core.
Variables (Q : nat) (L M delta epsilon : R).
Hypotheses (Q_pos : (0 < Q)%N) (menne_epsilon : mk2_8_2_menne_epsilon Q L M delta epsilon).

(** Source for [mk2_8_2_menne_conclusion]: MK2, proof of the Lipschitz
    bound, p. 35: under the hypotheses of 8.2, Menne (2012), Lemma
    5.7(1)–(7) hold for V' = V⌞(U_0 × G(n, m)), with B, A, X = X_1 and f
    those of V. Proof step. *)
Lemma mk2_8_2_menne_conclusion (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) :
  mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= epsilon ->
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) C r gamma in
  let A := C `\` B in
  mk2_8_2_f_requirement mu p q A f ->
  let V' := @allard_local_open_restrict R (m + k) m U (mk2_8_2_U0 T r h) V in
  [/\ menne2012_5_7_conclusion L delta p q V' gamma f,
    menne_3_15_bad_set (local_varifold_weight V')
      (@allard_local_total_first_variation R (m + k) m (mk2_8_2_U0 T r h) V')
      (menne_local_tilt T V') C r gamma = B,
    menne2012_X1 (local_varifold_weight V') p A r Q = mk2_8_2_X mu p A Q,
    forall S, S `<=` mk2_8_2_U0 T r h -> local_varifold_weight V' S = mu S &
    forall z c, mk2_8_2_U0 T r h z ->
      partial_function_graph (metric_density m (local_varifold_weight V')) z c <->
      partial_function_graph (metric_density m mu) z c].
Proof.
move=> data gamma_range C mu B A requirement V'.
have [[_ _ r_pos _ _] projections [_ sub_U0 _ integral_V _] _ _] := data.
have is_V := integral_V.1.
have [weight_eq _ _ upper_eq density_eq] := mk2_8_2_restriction_agreement sub_U0 is_V.
have bad_eq := mk2_8_2_restriction_bad_set sub_U0 is_V gamma r_pos.
have sub_C : C `<=` mk2_8_2_U0 T r h by exact: mk2_8_2_cylinder_U0.
have sub_A : A `<=` C by move=> z [].
have [X_eq requirement_eq] := @mk2_8_2_X_congr R m k (local_varifold_weight V') mu p q A Q f
  (fun z hz => upper_eq z (sub_C z (sub_A z hz)))
  (fun z c hz => density_eq z c (sub_C z (sub_A z hz))).
have X1_eq : menne2012_X1 (local_varifold_weight V') p A r Q = mk2_8_2_X mu p A Q.
  by rewrite -X_eq (mk2_8_2_X_menne _ projections sub_A Q_pos).
split=> //.
apply: menne_epsilon.2; first exact: mk2_8_2_restricted_hypotheses.
rewrite bad_eq -/B -/A.
move=> x z hx hz.
have hx' : mk2_8_2_X (local_varifold_weight V') p A Q x by rewrite X_eq -X1_eq.
exact: (proj2 requirement_eq requirement x z hx' hz).
Qed.

(** Source for [mk2_8_2_lipschitz_core]: MK2, Lemma 8.2, p. 35:
    Lip f ≤ L, by Menne (2012), Lemma 5.7(4), applied to V'. Proof
    step. *)
Theorem mk2_8_2_lipschitz_core (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) :
  mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= epsilon ->
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) C r gamma in
  let A := C `\` B in
  mk2_8_2_f_requirement mu p q A f ->
  menne2012_lipschitz_bound (mk2_8_2_X mu p A Q) f L.
Proof.
move=> data gamma_range C mu B A requirement.
have [conclusion bad_eq X1_eq _ _] :=
  mk2_8_2_menne_conclusion data gamma_range requirement.
move: conclusion=> [_ [_ [_ [lipschitz _]]]].
by move: lipschitz; rewrite /= bad_eq -/A X1_eq.
Qed.

End Core.

(** Source for [mk2_8_2_lipschitz_of]: MK2, Lemma 8.2, pp. 33–35: there
    exists 0 < ε ≤ 1 such that, under the hypotheses (i)–(x) with
    γ ∈ (0, ε], Lip f ≤ L; from the exact statement of Menne (2012),
    Lemma 5.7. Direct formalisation (conditional on 5.7). *)
Theorem mk2_8_2_lipschitz_of :
  menne2012_5_7_statement R ->
  forall (Q : nat) (L M delta : R), (0 < Q)%N -> 0 < L -> 1 <= M -> 0 < delta < 1 / 2 ->
  exists epsilon : R, 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek) (U : set X)
      (V : set (Loc U) -> \bar R) (f : Em -> QQ Q),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` B in
    mk2_8_2_f_requirement mu p q A f ->
    menne2012_lipschitz_bound (mk2_8_2_X mu p A Q) f L.
Proof.
move=> statement Q L M delta Q_pos L_pos M_ge1 /andP [delta_pos delta_half].
case: (posnP (m + k)%N)=> [n_zero | n_pos].
  exists 1; split; first by rewrite ltr01 lexx.
  move=> gamma r h T p q U V f _ [[m2 _ _ _ _] _ _ _ _].
  exfalso; move: m2; apply/negP; rewrite -ltnNge.
  by apply: leq_ltn_trans (leq_addr k m) _; rewrite n_zero.
have delta_range : 0 < delta <= 1.
  rewrite delta_pos /=; apply: le_trans (ltW delta_half) _.
  by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
have [epsilon epsilon_le1 menne_epsilon] :=
  mk2_8_2_epsilon_choice statement n_pos Q_pos L_pos M_ge1 delta_range.
exists epsilon; split; first by rewrite menne_epsilon.1 epsilon_le1.
move=> gamma r h T p q U V f gamma_range data.
have core := mk2_8_2_lipschitz_core Q_pos menne_epsilon data gamma_range.
exact: core.
Qed.

End LipschitzBound.
