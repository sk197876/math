(** Federer (1969), 2.4.2, p. 81, applied in 4.3.2 (2), p. 438:
    measurability of a function whose upper and lower integrals agree
    and are finite.

    Federer's integral of 2.4.2 records the measurability of the
    integrand together with the equality of its upper and lower
    integrals.  In 4.3.2 (2) the integrand y |-> |Phi(y)| M<T,f,y> is
    only shown to have equal upper and lower integrals (p. 439).  The
    missing measurability is the general fact proved here, a proof
    detail which Federer leaves to the reader.

    Proof.  Let a be the common finite value.  For every j choose a
    lower function u_j (2.4.2) with integral b_j > a - 1/(j+1), a total
    extension h_j of u_j (2.3.2), and set g = sup_j h_j, which is mu
    measurable (2.3.2, p. 74).  Almost everywhere h_j <= f for every j,
    hence g <= f.  The nonnegative function e = max(0, f - g) satisfies
    e <= f - h_j almost everywhere, so that, by the subadditivity of the
    upper integral and 2.4.2, integral^* e <= a - b_j < 1/(j+1).
    Hence integral^* e = 0 and e = 0 almost everywhere, which yields
    f = g almost everywhere; thus f is mu measurable (2.3.2, p. 73).

    The statement concerns total functions f : X -> \bar R, as needed
    in 4.3.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  ExtendedRealPartial PartialFunctionUP PartialFunctionBasic
  PartialFunctionPair PartialFunctionPostcomposition
  PartialFunctionBinaryOperation PartialExtendedArithmetic
  PartialExtendedOrderLoci PartialFunctionExtensionUP
  PartialFunctionSupremumUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableAlmostModification MeasurableTotalBasic
  MeasurableTotalExtension MeasurableCountableSupremum BorelFunctionBasic
  MeasurableRealEmbedding MeasureStepFunctionUP MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralNegation
  MeasureUpperIntegralSubadditive MeasureUpperIntegralMonotone
  MeasureUpperIntegralNonnegative ZeroUpperIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [measure_bounds_gap_le]: supporting pointwise
    inequality in the proof detail for Federer 2.4.2, p. 81, used in
    4.3.2 (2), p. 438: if r <= w <= z then max(0, z - w) <= z - r. *)
Lemma measure_bounds_gap_le (R : realType) (z w : \bar R) (r : R) :
  r%:E <= w -> w <= z -> maxe 0 (z - w) <= z - r%:E.
Proof.
move: z w => [z| |] [w| |] hrw hwz.
- rewrite -!EFinB ge_max !lee_fin; rewrite !lee_fin in hrw hwz.
  by apply/andP; split; lra.
- by move: hwz; rewrite leNgt ltry.
- by move: hrw; rewrite leNgt ltNyr.
- exact: leey.
- exact: leey.
- by move: hrw; rewrite leNgt ltNyr.
- by move: hrw hwz => /le_trans h /h; rewrite leNgt ltNyr.
- by move: hrw hwz => /le_trans h /h; rewrite leNgt ltNyr.
- by move: hrw; rewrite leNgt ltNyr.
Qed.

(** Source for [measure_bounds_gap_zero]: supporting pointwise
    equality in the proof detail for Federer 2.4.2, p. 81, used in
    4.3.2 (2), p. 438: if r <= w <= z and max(0, z - w) = 0, then
    z = w. *)
Lemma measure_bounds_gap_zero (R : realType) (z w : \bar R) (r : R) :
  r%:E <= w -> w <= z -> maxe 0 (z - w) = 0 -> z = w.
Proof.
move: z w => [z| |] [w| |] hrw hwz he.
- have h1 : z%:E - w%:E <= maxe 0 (z%:E - w%:E).
    by rewrite le_max lexx orbT.
  rewrite he -EFinB lee_fin in h1; rewrite lee_fin in hwz.
  by congr EFin; apply/eqP; rewrite eq_le; apply/andP; split; lra.
- by move: hwz; rewrite leNgt ltry.
- by move: hrw; rewrite leNgt ltNyr.
- by move: he; rewrite (_ : +oo - w%:E = +oo) // maxey.
- by [].
- by move: hrw; rewrite leNgt ltNyr.
- by move: hrw hwz => /le_trans h /h; rewrite leNgt ltNyr.
- by move: hrw hwz => /le_trans h /h; rewrite leNgt ltNyr.
- by move: hrw; rewrite leNgt ltNyr.
Qed.

(** Source for [measure_bounds_vanish]: supporting Archimedean step
    in the proof detail for Federer 2.4.2, p. 81, used in 4.3.2 (2),
    p. 438: 0 <= E <= c_j < 1/(j+1) for every j implies E = 0. *)
Lemma measure_bounds_vanish (R : realType) (E : \bar R) (c : nat -> R) :
  0 <= E -> (forall j, E <= (c j)%:E) ->
  (forall j, (c j < (j.+1%:R)^-1)%R) -> E = 0.
Proof.
move: E => [r| |] h0 hE hc.
- rewrite lee_fin in h0; suff -> : r = 0%R by [].
  apply/eqP.
  rewrite eq_le h0 andbT leNgt; apply/negP=> hr.
  have hj : (((Num.truncn r^-1).+1%:R)^-1 < r)%R.
    by rewrite -invf_plt ?posrE ?ltr0Sn // truncnS_gt.
  have := hE (Num.truncn r^-1); have := hc (Num.truncn r^-1).
  rewrite lee_fin=> h1 h2.
  by have := lt_trans (le_lt_trans h2 h1) hj; rewrite ltxx.
- by have := hE 0%N; rewrite leNgt ltry.
- by move: h0; rewrite leNgt ltNyr.
Qed.

(** Source for [measure_bounds_real_gap]: supporting real
    arithmetic in the proof detail for Federer 2.4.2, p. 81, used in
    4.3.2 (2), p. 438: a - e < b implies a - b < e, and a <= a - e is
    impossible for e > 0. *)
Lemma measure_bounds_real_gap (R : realType) (a e b : R) :
  ((a - e < b -> a - b < e) /\ (0 < e -> a <= a - e -> False))%R.
Proof. by split=> *; lra. Qed.

Section MeasureBoundsMeasurability.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Variable f : X -> \bar R.
Local Notation F := (partial_function_total (f : X -> extended_real_line R)).

(** Source for [measure_bounds_lower_steps]: the lower functions in
    Federer 2.4.2, p. 81: if the lower integral of f equals a finite
    a, then for every e > 0 some lower function u has integral b with
    a - e < b <= a.  Supporting lemma. *)
Lemma measure_bounds_lower_steps (a e : R) :
  measure_lower_integral mu F = a%:E -> (0 < e)%R ->
  exists u b, is_measure_lower_function mu F u /\
    is_measure_step_integral mu u b%:E /\ (a - e < b)%R /\ (b <= a)%R.
Proof.
move=> hl he; have hsp := measure_lower_integral_specification mu F.
have [u [bb [hu [hb hlt]]]] : exists u bb, is_measure_lower_function mu F u
    /\ is_measure_step_integral mu u bb /\ (a - e)%:E < bb.
  apply: contrapT=> hno.
  have : measure_lower_integral mu F <= (a - e)%:E.
    apply: hsp.2=> b [u [hu hb]]; rewrite leNgt; apply/negP=> hlt.
    by apply: hno; exists u, b.
  by rewrite hl lee_fin; exact: (measure_bounds_real_gap a e a).2.
have hle : bb <= a%:E by rewrite -hl; apply: hsp.1; exists u.
move: bb hb hlt hle=> [b| |] hb hlt hle.
- by exists u, b; rewrite -lte_fin -lee_fin.
- by move: hle; rewrite leNgt ltry.
- by move: hlt; rewrite ltNge leNye.
Qed.

(** Source for [measure_bounds_equal_measurable]: Federer 2.4.2,
    p. 81, the integral of a function whose upper and lower integrals
    coincide: if they are equal and finite, the function is mu
    measurable, so that its integral exists in the sense of 2.4.2.
    Supporting lemma for the integral in 4.3.2 (2), p. 438 (proof
    detail; see the header). *)
Theorem measure_bounds_equal_measurable (a : R) :
  measure_upper_integral mu F = a%:E -> measure_lower_integral mu F = a%:E ->
  is_measure_measurable_function mu F.
Proof.
move=> hup hlo.
have hfin r : (r%:E : \bar R) \is a fin_num by rewrite fin_numElt ltNyr ltry.
have hex j : exists q : partial_function X (real_line_metric R) * R,
    is_measure_lower_function mu F q.1 /\
    is_measure_step_integral mu q.1 q.2%:E /\
    (a - (j.+1%:R)^-1 < q.2)%R /\ (q.2 <= a)%R.
  have hj : (0 < (j.+1%:R : R)^-1)%R by rewrite invr_gt0 ltr0Sn.
  have [u [b hub]] := measure_bounds_lower_steps hlo hj.
  by exists (u, b).
have [p hp] := choice hex.
have hext j : exists h' : X -> real_line_metric R,
    is_partial_function_total_extension (p j).1 h' /\
    is_measure_measurable_function mu (partial_function_total h').
  have [hs _] := (hp j).1.
  have [h' [he [_ hmh]]] := @measurable_function_total_extension R X _ mu hm
    (p j).1 (0%R : R) (step_function_measurable hs).
  by exists h'.
have [h hh] := choice hext.
pose H j := partial_function_total
  (fun x => ((h j x : R)%:E : extended_real_line R)).
have hHm j : is_measure_measurable_function mu (H j).
  apply: (@measurable_total_borel_postcomposition R X _ _ mu hm (h j)
    (fun y : real_line_metric R => (y%:E : extended_real_line R))).
    exact: (hh j).2.
  apply: continuous_borel_function; exact: real_extended_embedding_continuous.
pose g x := ereal_sup [set (h j x : R)%:E | j in [set: nat]].
have hhg x j : (h j x : R)%:E <= g x by apply: ereal_sup_ubound; exists j.
have hGm : is_measure_measurable_function mu
    (partial_function_total (g : X -> extended_real_line R)).
  apply: (@measurable_countable_supremum R X nat mu hm setT H _
    (countableP _)); first by move=> j _; exact: hHm.
  split.
  - apply/seteqP; split=> x _; last by exists (g x).
    by move=> j _; exists (h j x : R)%:E.
  - by move=> x y <- z [j [_ <-]]; exact: hhg.
  - move=> x y <- b hb; apply: ge_ereal_sup=> z [j _ <-]; apply: hb.
    by exists j.
pose Good := \bigcap_(j in [set: nat]) [set x | (h j x : R)%:E <= f x].
have hGood : measure_almost_everywhere mu Good.
  apply: (@measure_almost_everywhere_countable R X nat mu hm setT _
    (countableP _))=> j _; have [_ hloc] := (hp j).1.
  apply: (measure_almost_everywhere_mono hm _ hloc)=> x [y [z [hy [hz hyz]]]].
  by rewrite /= ((hh j).1 x y hy) hz.
pose e x := maxe 0 (f x - g x).
have hgf x : Good x -> g x <= f x.
  by move=> hx; apply: ge_ereal_sup=> z [j _ <-]; exact: hx.
have hej j : measure_upper_integral mu (partial_function_total e) <=
    (a - (p j).2)%:E.
  have hlow : ((p j).2)%:E <= measure_lower_integral mu (H j).
    apply: (measure_lower_integral_specification mu (H j)).1.
    exists (p j).1; split; last exact: (hp j).2.1.
    split; first exact: ((hp j).1).1.
    apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain
      (step_function_measurable ((hp j).1).1)))=> x [y hy].
    exists y, y%:E; split=> //; split; last exact: lexx.
    by rewrite /= ((hh j).1 x y hy).
  have hneg : measure_upper_integral mu
      (partial_extended_function_negate (H j)) <= - ((p j).2)%:E.
    by rewrite -[W in W <= _]oppeK -measure_lower_integral_negation // leeN2.
  have hadd : measure_upper_integral mu (partial_extended_function_add F
      (partial_extended_function_negate (H j))) <=
      a%:E + measure_upper_integral mu (partial_extended_function_negate (H j)).
    apply: (measure_upper_integral_subadditive hm).
      by rewrite hup /extended_add fin_num_adde_defr.
    by apply: (le_lt_trans (leeD2l _ hneg)); rewrite -EFinN -EFinD ltry.
  rewrite EFinB; apply: (le_trans _ (le_trans hadd (leeD2l _ hneg))).
  apply: (measure_upper_integral_monotone hm).
  apply: (measure_almost_everywhere_mono hm _ hGood)=> x hx.
  exists (e x), (f x - (h j x : R)%:E); split=> //; split.
    exists (f x, - (h j x : R)%:E); split; last split=> //.
      by split=> //; exists (h j x : R)%:E.
    apply: fin_num_adde_defl; exact: (hfin (- (h j x : R))%R).
  exact: (measure_bounds_gap_le (hhg x j) (hgf x hx)).
have hnn x : 0 <= e x by rewrite le_max lexx.
have he0 : measure_upper_integral mu (partial_function_total e) = 0.
  apply: (measure_bounds_vanish (c := fun j => (a - (p j).2)%R)).
  - apply: (measure_upper_integral_nonnegative hm).
    apply: (measure_almost_everywhere_mono hm _
      (measure_almost_everywhere_true hm))=> x _.
    by exists (e x); split.
  - exact: hej.
  - by move=> j; exact: (measure_bounds_real_gap _ _ _).1 (hp j).2.2.1.
have hz := nonnegative_zero_upper_integral_almost_zero hm hnn he0.
have hae : measure_almost_equal mu
    (partial_function_total (g : X -> extended_real_line R)) F.
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_and hm hGood hz))=> x [hx hx0].
  exists (f x); split=> //.
  exact: (esym (measure_bounds_gap_zero (hhg x 0%N) (hgf x hx) hx0)).
exact: (measurable_function_almost_equal hm hGm hae).
Qed.

End MeasureBoundsMeasurability.
