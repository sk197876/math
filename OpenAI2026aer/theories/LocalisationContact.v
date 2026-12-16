(** OpenAI (2026), Lemma 4.2. Passage from the sign of
    the residual at a contact to both estimates for the source. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureIntegralUP
  MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph LebesgueScalarMeasure StieltjesDistributionFunction.
From OpenAI2026aer Require Import ContactInterval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section LocalisationContact.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation mm := (@lebesgue_scalar_is_measure R).
Local Notation int a b f v := (is_measure_subset_integral mu `[a,b]
  (real_total_integrand f) v%:E).

(** Source for [aer_localisation_interval]: blueprint
    eq:ct:localized-cumulative. The integral of f is nonnegative.
    On the interval f is bounded above by a positive constant
    times g. A continuous representative of g on the interval
    suffices. *)
Lemma aer_localisation_interval (s u w v : R) (f g : R -> R) (G : line -> line) :
  s <= u -> 0 < w -> 0 <= v -> int s u f v -> continuous G ->
  (forall t, s <= t <= u -> G t = g t) ->
  (forall t, s <= t <= u -> f t <= w*g t) ->
  exists y, 0 <= y /\ int s u g y.
Proof.
move=> su wp vp fi cg eqn bound.
pose A : set R := `[s,u].
pose cut := fun (h : R -> R) (t : R) => if t \in A then h t else 0.
have on h t (ht : A t) : cut h t = h t by rewrite /cut (mem_set ht).
have off h t (ht : ~ A t) : cut h t = 0.
  by rewrite /cut ifN //; apply/negP=> /set_mem.
have val h a := @real_subset_integral_total R _ mu A h (cut h) a (on h) (off h).
have hi := (@aer_contact_integral_value R s u G su cg).
have ig : int s u g (aer_contact_integral s u G).
  apply: (val g _).2.
  have same : cut g = cut G.
    apply: funext=> t; rewrite /cut.
    case: ifP=> // /set_mem ht.
    by rewrite eqn //; move: ht; rewrite /A /= in_itv.
  by rewrite same; apply: (val G _).1.
exists (aer_contact_integral s u G); split=> //.
have high := real_total_integral_scale mm w ((val g _).1 ig).
suff le : v <= w * aer_contact_integral s u G.
  by rewrite -(ler_pM2l wp) mulr0; exact (le_trans vp le).
apply: (real_total_integral_le mm ((val f _).1 fi) high)=> t.
rewrite /cut; case: ifP=> [/set_mem ht|_]; last by rewrite mulr0.
by apply: bound; move: ht; rewrite /A /= in_itv.
Qed.

(** Source for [aer_localisation_contact]: OpenAI (2026), Lemma 4.2,
    blueprint eq:ct:localized-cumulative. Keep the weight on the
    right when integrating the difference. Strict positivity of
    the background is used only at the contact itself. *)
Theorem aer_localisation_contact (s rho w e : R) (F H L V : R -> R)
    (G : line -> line) :
  0 < s -> s <= rho -> 0 <= w -> w <= 1 -> 0 < e -> 0 < V s ->
  (forall t, s <= t <= rho -> 0 <= H t /\ 0 <= V t) ->
  (forall t, s <= t <= rho -> F t <= w*L t - (e/2)*V t) ->
  0 <= F s - H s ->
  (forall u, s <= u <= rho -> exists z, 0 <= z /\
    int s u (fun t => t * (F t - H t)) z) ->
  continuous G -> (forall t, s <= t <= rho -> G t = L t - (e/2)*V t) ->
  [ /\ 0 < w, H s + (e/2)*V s <= L s &
    forall u, s <= u <= rho -> exists z, 0 <= z /\
      int s u (fun t => t * (L t - (e/2)*V t)) z ].
Proof.
move=> sp sr w0 w1 ep vs pos bound sign integral cg rep.
have sq : s <= s <= rho by rewrite lexx.
have hs := (pos s sq).1.
have start := bound s sq.
have cost := mulr_gt0 (ltac:(by lra) : 0 < e/2) vs.
have high : 0 < w*L s by lra.
have wp : 0 < w.
  case: (ltP 0 w)=> // le.
  have eqn : w = 0 by lra.
  by rewrite eqn mul0r ltxx in high.
have lp : 0 < L s by rewrite -(ltr_pM2l wp) mulr0.
split=> //; first by nra.
move=> u it.
have [v [vp iv]] := integral u it.
have [su ur] := andP it.
have cv : continuous (fun t : line => (t * G t : line)).
  move=> t; exact (@continuousM R line id G t (@cvg_id line (nbhs t)) (cg t)).
have sub t : s <= t <= u -> s <= t <= rho.
  move=> /andP[st tu]; by rewrite st (le_trans tu ur).
apply: (@aer_localisation_interval s u w v _ _ _ su wp vp iv cv).
- by move=> t h; rewrite rep //; exact: sub.
move=> t h.
have tr := sub t h.
have [ht vt] := pos t tr.
have upper := bound t tr.
have tp := ltW (lt_le_trans sp (andP h).1).
have nonneg := mulr_ge0 (ltac:(by lra) : 0 <= e/2) vt.
rewrite mulrCA; apply: (ler_wpM2l tp).
have := ler_wpM2r nonneg w1; nra.
Qed.
End LocalisationContact.
