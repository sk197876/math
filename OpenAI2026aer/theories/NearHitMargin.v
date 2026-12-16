(** OpenAI (2026), Proposition 4.3. The sign after removal of
    the tails in the contact inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP MeasureSubsetIntegral LebesgueScalarMeasure.
From OpenAI2026aer Require Import InwardCalculus ContactInterval ContactPrimitive
  ContactPotential ContactTransfer.
From OpenAI2026aer Require Import LocalisationContact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitMargin.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

(** Source for [aer_near_hit_extension]: blueprint
    eq:ct:localized-cumulative. Use the fixed lower scale as
    the argument of both functions below the contact. *)
Lemma aer_near_hit_extension (S H : R -> R) (s : R) :
  0 < s ->
  (forall r, 0 < r -> exists a, D S r a) ->
  (forall r, 0 < r -> exists a, D H r a) ->
  exists G : line -> line, continuous G /\ forall t, s <= t -> t*(S t-H t) = G t.
Proof.
move=> sp ds dh.
pose u (t : line) : line := Num.max s t.
have cu : continuous u.
  move=> t; exact (@continuous_max R line (fun _ => s) id t
    (@cst_continuous line line s t) (@cvg_id line (nbhs t))).
have cont (F : R -> R) (d : forall r, 0 < r -> exists a, D F r a) :
    continuous (fun t => (F (u t) : line)).
  move=> t.
  have up : 0 < u t by rewrite /u lt_max sp.
  have [a df] := d _ up.
  exact (@continuous_comp line line line u F t (cu t) (real_derivative_continuous_at df)).
have cs := cont S ds.
have ch := cont H dh.
exists (fun t => t*(S (u t)-H (u t))); split.
- move=> t; exact (@continuousM R line id _ t (@cvg_id line (nbhs t))
    (@continuousB R R^o line _ _ t (cs t) (ch t))).
by move=> t st; rewrite /u (max_r st).
Qed.

Variables (P S V H : R -> R) (s rho e d h : R).

(** Source for [aer_near_hit_margin]: blueprint
    eq:ct:nearhit-bank and eq:ct:localized-cumulative.
    P is the periodic source, S its truncated Euclidean
    counterpart. The integral keeps at least one quarter of
    the background density available for the variation error. *)
Theorem aer_near_hit_margin :
  0 < s -> s <= rho -> 0 <= e -> 0 <= h ->
  h + e/2*V s <= P s ->
  (forall t, s <= t <= rho ->
    [ /\ d <= V t, 0 <= H t <= e/4*V t & `|P t-S t| <= e/4*d ]) ->
  (forall t, 0 < t -> exists a, D S t a) ->
  (forall t, 0 < t -> exists a, D H t a) ->
  (forall t, s <= t <= rho -> exists z, 0 <= z /\
    int s t (fun r => r*(P r-e/2*V r)) z) ->
  [ /\ h + H s <= S s, 0 <= S s,
    exists G : line -> line, continuous G /\
      forall t, s <= t <= rho -> t*(S t-H t) = G t &
    forall t, s <= t <= rho -> exists z, 0 <= z /\
      int s t (fun r => r*(S r-H r)) z ].
Proof.
move=> sp sr ep hp sign data ds dh cumulative.
have cmp t (it : s <= t <= rho) : P t-e/2*V t <= S t-H t.
  have [dv /andP[_ high] gap] := data t it.
  have bound := le_trans (ler_norm _) gap.
  have paid := ler_wpM2l (divr_ge0 ep (ler0n R 4)) dv.
  by lra.
have first : s <= s <= rho by rewrite lexx.
have start := cmp s first.
have [G [cg eqn]] := @aer_near_hit_extension S H s sp ds dh.
split; first by lra.
- by have [_ /andP[h0 _] _] := data s first; lra.
- exists G; split=> // t /andP[st _]; exact (eqn t st).
move=> t it; have /andP[st tr] := it.
have [z [zp iz]] := cumulative t it.
apply: (@aer_localisation_interval R s t 1 z _ _ G st ltr01 zp iz cg).
- by move=> r /andP[sr' _]; rewrite (eqn r sr').
move=> r /andP[sr' rt]; rewrite mul1r.
exact (ler_wpM2l (le_trans (ltW sp) sr') (cmp r (introT andP (conj sr' (le_trans rt tr))))).
Qed.
End NearHitMargin.
