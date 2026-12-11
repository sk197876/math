(** MK2.tex, thm:ho, ll. 2750–3105 (cf. Federer 1969, 5.2.15,
    pp. 554–558): reduction of [ho_statement] to the estimate at
    order 2, the step from order q - 1 to order q, and the
    homogeneous estimate.

    - [ho_derivative_term]: the summand rho^(p-1) scaled(D^p f) of
      [ho_derivative_sum]; [ho_derivative_sum_recr] splits off the last
      summand; [ho_derivative_sum_le]: the sum increases with the
      radius.
    - [ho_hypotheses_lower]: hypotheses (i)–(vii) at order q + 1 give
      them at order q >= 2.
    - [ho_estimate_property], [ho_step_property],
      [ho_homog_property]: the estimate (est) at order q with constant
      Delta; the bound of the new summand at order q in terms of an
      upper bound F of the sum at order q - 1 on B(b, rho_(q-1)), with
      exponent (q+1)^2 (MK2 ll. 3040–3050); the estimate (homog).
    - [ho_estimate_induction]: (est) at order 2 and the steps give
      (est) at every order q >= 2, with the recursion of Gamma_p.
    - [ho_statement_of_properties]: 5.2.14, (est) at order 2, the
      steps and (homog) give [ho_statement]; the smallness threshold
      eps is chosen before q. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormMetric NormRegularity CurrentMapDifferential SymmetricForms
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls RealPower
  HolderConstant RegularityStatement HoStatement HoScaledNormLaws
  HoQualitative HoQ2Setup HoTheoremArith.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoTheoremSkeleton.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation ZNY :=
  (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation sum := (@ho_derivative_sum R m k).

(** Source for [ho_derivative_term]: MK2 thm:ho (est), l. 2840: the
    summand rho^(p-1) |D^p f|_(delta, B(b, r), rho). *)
Definition ho_derivative_term (f : X -> Y) (b : T) (rho r delta : R)
    (p : nat) : \bar R :=
  ((rho ^+ p.-1)%:E *
    @ho_scaled_norm R T (ho_jet_metric R m k p) (ZNY p)
      (regularity_jet hY (Bo b rho) f p : T -> ho_jet_metric R m k p)
      (B b r) rho delta)%E.

(** Source for [ho_derivative_sum_recr]: MK2 thm:ho (est), l. 2840:
    the sum through order q + 1 is the sum through order q plus the
    summand of order q + 1. *)
Lemma ho_derivative_sum_recr (f : X -> Y) (b : T) (rho r delta : R)
    (q : nat) :
  sum f b rho r delta q.+1 =
    (sum f b rho r delta q + ho_derivative_term f b rho r delta q.+1)%E.
Proof. by rewrite /ho_derivative_sum big_nat_recr. Qed.

(** Source for [ho_closed_ball_le]: B(b, r) is contained in B(b, r')
    for r <= r'. *)
Lemma ho_closed_ball_le (b : T) (r r' : R) : r <= r' -> B b r `<=` B b r'.
Proof. by move=> hr x hx; exact: le_trans hx hr. Qed.

(** Source for [ho_derivative_term_le]: MK2 thm:ho (est), l. 2842: the
    summand increases with the radius. *)
Lemma ho_derivative_term_le (f : X -> Y) (b : T) (rho r r' delta : R)
    (p : nat) :
  0 <= rho -> 0 < delta -> r <= r' ->
  (ho_derivative_term f b rho r delta p <=
    ho_derivative_term f b rho r' delta p)%E.
Proof.
move=> hrho hd hr; rewrite /ho_derivative_term.
apply: (lee_wpmul2l (x := (rho ^+ p.-1)%:E)).
  by rewrite lee_fin exprn_ge0.
by apply: ho_scaled_norm_le=> //; exact: ho_closed_ball_le.
Qed.

(** Source for [ho_derivative_sum_le]: MK2 thm:ho (est), l. 2842: the
    sum increases with the radius; this gives the half-radius bound
    from rho/2 < rho_q. *)
Lemma ho_derivative_sum_le (f : X -> Y) (b : T) (rho r r' delta : R)
    (q : nat) :
  0 <= rho -> 0 < delta -> r <= r' ->
  (sum f b rho r delta q <= sum f b rho r' delta q)%E.
Proof.
move=> hrho hd hr; apply: lee_sum=> p _.
exact: ho_derivative_term_le.
Qed.

(** Source for [ho_hypotheses_lower]: MK2 thm:ho, hypotheses (i)–(vii),
    ll. 2754–2795: at order q + 1 they imply those at order q >= 2. *)
Lemma ho_hypotheses_lower (c M : R) (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) (b : T)
    (rho : R) (Z : set P) (alpha : nat -> R) :
  (2 <= q)%N -> ho_hypotheses c M q.+1 V G U f delta A b rho Z alpha ->
  ho_hypotheses c M q V G U f delta A b rho Z alpha.
Proof.
move=> hq [_ [hV [hG [hU [hf [hh [hUV [hEL [hA [hr [hBU [hZV [hZ [hBZ
  [hal hW]]]]]]]]]]]]]]].
have hG' := norm_class_lower (leqnSn _) hG.
have hal' : forall (p : nat) (w : P), (p <= q.+1)%N -> Z w ->
    ZNG p (regularity_integrand_jet V G p w) <= alpha p.
  by move=> p w hp hw; apply: hal=> //; exact: leq_trans hp (leqnSn _).
exact: (conj hq (conj hV (conj hG' (conj hU (conj hf (conj hh (conj hUV
  (conj hEL (conj hA (conj hr (conj hBU (conj hZV (conj hZ (conj hBZ
  (conj hal' hW))))))))))))))).
Qed.

(** Source for [ho_estimate_property]: MK2 thm:ho (est), ll. 2836–2843:
    under (i)–(viii) with threshold eps, the sum of the scaled norms
    of D^1 f, ..., D^q f on B(b, rho_q) is at most Gamma_q. *)
Definition ho_estimate_property (c M delta eps : R) (q : nat) (Delta : R) :=
  forall (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (E : R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    ho_E U f b rho delta = E%:E ->
    ho_smallness eps V U f delta b rho alpha ->
    (sum f b rho (ho_radius rho q) delta q <=
      (ho_gamma Delta (ho_lambda rho alpha q) E q)%:E)%E.

(** Source for [ho_step_property]: MK2 thm:ho proof, ll. 2962–3050:
    under (i)–(viii) at order q, if F >= 0 bounds the sum through
    order q - 1 on B(b, rho_(q-1)), then the summand of order q on
    B(b, rho_q) is at most C (Lambda (1 + F))^((q+1)^2). *)
Definition ho_step_property (c M delta eps : R) (q : nat) (C : R) :=
  forall (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (E F : R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    ho_E U f b rho delta = E%:E ->
    ho_smallness eps V U f delta b rho alpha ->
    0 <= F ->
    (sum f b rho (ho_radius rho q.-1) delta q.-1 <= F%:E)%E ->
    (ho_derivative_term f b rho (ho_radius rho q) delta q <=
      (C * (ho_lambda rho alpha q * (1 + F)) ^+ (q.+1 ^ 2))%:E)%E.

(** Source for [ho_homog_property]: MK2 thm:ho (homog), ll. 2846–2851:
    if G is independent of its first two variables, then under
    (i)–(vii), alpha_3 E <= eps and E <= 1 the sum on B(b, rho_q) is
    at most Delta_0(Lambda_0) E. *)
Definition ho_homog_property (c M delta eps : R) (q : nat)
    (Delta0 : R -> R) :=
  forall (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (E : R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
    ho_E U f b rho delta = E%:E ->
    alpha 3%N * E <= eps -> E <= 1 ->
    (sum f b rho (ho_radius rho q) delta q <=
      (Delta0 (ho_lambda_zero alpha q) * E)%:E)%E.

(** Source for [ho_estimate_step]: MK2 thm:ho proof, ll. 3040–3050:
    (est) at order q >= 2 and the step at order q + 1 give (est) at
    order q + 1 with Delta = max{Delta', 1 + C}. *)
Lemma ho_estimate_step (c M delta eps : R) (q : nat) (Delta C : R) :
  0 < delta -> (2 <= q)%N -> 0 <= Delta -> 0 <= C ->
  ho_estimate_property c M delta eps q Delta ->
  ho_step_property c M delta eps q.+1 C ->
  ho_estimate_property c M delta eps q.+1 (Num.max Delta (1 + C)).
Proof.
move=> hd; case: q=> [//|q] hq hD hC hest hstep V G U f A b rho Z alpha E
  hyp hE hsm.
have [E' [hE' hE0]] := ho_E_finite hd hyp.
move: hE'; rewrite hE=> /eqP; rewrite eqe=> /eqP hEE; subst E'.
have hyp' := ho_hypotheses_lower hq hyp.
have hrho : 0 < rho by have [_ [_ [_ [_ [_ [_ [_ [_ [_ [h _]]]]]]]]]] := hyp.
set L := ho_lambda rho alpha q.+2.
set D' := Num.max Delta (1 + C).
have hL1 : 1 <= L by exact: ho_lambda_ge1.
have hL0 : 0 <= L by exact: le_trans hL1.
have hL' : 0 <= ho_lambda rho alpha q.+1.
  exact: le_trans (ho_lambda_ge1 _ _ _).
have hDD : Delta <= D' by rewrite le_max lexx.
have hD1 : 1 + C <= D' by rewrite le_max lexx orbT.
set F := ho_gamma Delta (ho_lambda rho alpha q.+1) E q.+1.
have hF0 : 0 <= F by exact: ho_gamma_ge0.
have hsumq := hest V G U f A b rho Z alpha E hyp' hE hsm.
have hterm := hstep V G U f A b rho Z alpha E F hyp hE hsm hF0 hsumq.
have hFG : F <= ho_gamma D' L E q.+1.
  apply: ho_gamma_le=> //; exact: ho_lambda_le (leqnSn _).
rewrite ho_derivative_sum_recr.
apply: le_trans (_ : (F + C * (L * (1 + F)) ^+ (q.+3 ^ 2))%:E <= _)%E.
  rewrite EFinD; apply: leeD=> //.
  apply: le_trans hsumq.
  apply: ho_derivative_sum_le=> //; first exact: ltW.
  exact: ltW (ho_radius_lt _ hrho).
by rewrite lee_fin; exact: ho_gamma_absorb.
Qed.

(** Source for [ho_estimate_induction]: MK2 thm:ho proof, ll. 2953–3050:
    (est) at order 2 and the steps give (est) at every order q >= 2. *)
Lemma ho_estimate_induction (c M delta eps : R) :
  0 < delta ->
  (exists Delta2, 0 <= Delta2 /\ ho_estimate_property c M delta eps 2 Delta2) ->
  (forall q, (3 <= q)%N -> exists C, 0 <= C /\
    ho_step_property c M delta eps q C) ->
  forall q, (2 <= q)%N -> exists Delta, 0 <= Delta /\
    ho_estimate_property c M delta eps q Delta.
Proof.
move=> hd h2 hstep; elim=> [|q ih] // hq.
have [hq1|hq2] := leqP q 1.
  have -> : q.+1 = 2%N by case: q hq hq1 {ih}=> [|[|]].
  exact: h2.
have [D [hD hP]] := ih hq2.
have [C [hC hS]] := hstep q.+1 hq2.
exists (Num.max D (1 + C)); split; first by rewrite le_max hD.
exact: ho_estimate_step.
Qed.

(** Source for [ho_statement_of_properties]: MK2 thm:ho, ll. 2750–3105:
    5.2.14, (est) at order 2, the steps and (homog) give the theorem;
    eps depends on m, n, delta, c, M only. *)
Theorem ho_statement_of_properties :
  federer_5_2_14_holds R m k ->
  (forall c M delta : R, 0 < c -> c < M -> 0 < delta -> delta < 1 ->
    exists eps : R, 0 < eps /\
    (exists Delta2, 0 <= Delta2 /\ ho_estimate_property c M delta eps 2 Delta2)
    /\ (forall q, (3 <= q)%N -> exists C, 0 <= C /\
      ho_step_property c M delta eps q C)
    /\ (forall q, (2 <= q)%N -> exists Delta0 : R -> R,
      ho_homog_property c M delta eps q Delta0)) ->
  ho_statement R m k.
Proof.
move=> h5214 hprop c M delta hc hcM hd0 hd1.
have [eps [heps [h2 [hst hhom]]]] := hprop c M delta hc hcM hd0 hd1.
exists eps; split=> // q hq.
have [Delta [_ hest]] := ho_estimate_induction hd0 h2 hst hq.
have [Delta0 hhq] := hhom q hq.
exists Delta, Delta0=> V G U f A b rho Z alpha hyp.
have [E [hE hE0]] := ho_E_finite hd0 hyp.
have hrho : 0 < rho by have [_ [_ [_ [_ [_ [_ [_ [_ [_ [h _]]]]]]]]]] := hyp.
have hconc := ho_conclusions_of_5_2_14 h5214 hc hd0 hd1 hyp.
have hhalf : ho_radius rho q >= rho / 2 by exact: ltW (ho_radius_half _ hrho).
exists E; split=> //; split.
  move=> hsm; split=> //=.
  have hb := hest V G U f A b rho Z alpha E hyp hE hsm.
  split=> //; apply: le_trans hb.
  by apply: ho_derivative_sum_le=> //; exact: ltW.
move=> hindep; split.
  have [_ [_ [hG [_ [_ [_ [hUV _]]]]]]] := hyp.
  apply: ho_homogeneous_omega_first=> //.
  by apply: norm_class_lower hG; apply: leq_trans hq _.
move=> ha3 hE1; split=> //=.
have hb := hhq V G U f A b rho Z alpha E hyp hindep hE ha3 hE1.
split=> //; apply: le_trans hb.
by apply: ho_derivative_sum_le=> //; exact: ltW.
Qed.
End HoTheoremSkeleton.
