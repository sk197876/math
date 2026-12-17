(** Federer (1969), 4.3.11, p. 449. To obtain an integral
    weighted slice, take integer multiplier values on
    the relevant compact fibre. Choose the boundaries of
    disjoint scalar bands among the regular levels of
    4.2.1, p. 395, and 4.3.6, p. 443. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint finmap
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground MetricClosedBalls CompactFiniteCover
  LebesgueScalarMeasure MeasureAlmostUP IntegralClosureZeroAtoms RealIntegerNumericalSum VitaliNonmeasurableSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope fset_scope.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegerBands.
Variable R : realType.
Local Notation c j := (j%:~R : R).
Local Notation h := ((1 : R)/2).

(** Source for [integer_band_radius]: supporting step for the corrected
    integral conclusion of Federer 4.3.11, p. 449. The proof places the
    finitely many integer weights in disjoint regular scalar bands. *)
Local Lemma integer_band_radius : 0 < h < 1.
Proof.
have h2 : (0 < 2%:R :> R) by rewrite ltr0n.
by apply/andP; split; [exact: divr_gt0 ltr01 h2|rewrite ltr_pdivrMr // mul1r ltr1n].
Qed.

(** Source for [integer_band_separation]: supporting step for the corrected
    integral conclusion of Federer 4.3.11, p. 449. The proof places the
    finitely many integer weights in disjoint regular scalar bands. *)
Local Lemma integer_band_separation (j k : int) : j <> k -> 1 <= `|c j-c k|.
Proof.
move=> hNe.
have hInt : @real_integers R (c j-c k) by exists (j-k)%Z; rewrite intrB.
have hQ : c j-c k != 0.
  rewrite -intrB intr_eq0 subr_eq0; exact/eqP.
have [l [hl ->]] := real_integer_nonzero_absolute_nat hInt hQ.
by change ((1%:R:R)<=l%:R); rewrite ler_nat.
Qed.

(** Source for [slice_transverse_integer_band_at]: the
    integer-valued case of the conclusion of Federer
    4.3.11, p. 449. A band has only its central integer. *)
Lemma slice_transverse_integer_band_at (j k : int) a b :
  c j-h<a -> a<c j -> c j<b -> b<c j+h ->
  (a<=c k /\ c k<=b) <-> j=k.
Proof.
move=> hA hAj hJb hB; split; last by move=> <-; split; exact: ltW.
move=> [ha hb]; apply: contrapT=> hNe.
have hFar := @integer_band_separation k j (fun e => hNe (esym e)).
have hNear : `|c k-c j| < h.
  rewrite ltr_norml; apply/andP; split; lra.
by move: (le_lt_trans hFar (lt_trans hNear (andP integer_band_radius).2)); rewrite ltxx.
Qed.

Variable X : topologicalType.
Variables (F : set X) (u : X -> real_line_metric R).
Hypotheses (hF : compact F) (hu : continuous u)
  (hInteger : forall x, F x -> @real_integers R (u x)).
Variable G : set (real_line_metric R).
Hypothesis hG : measure_almost_everywhere (@lebesgue_scalar_measure R) G.

(** Source for [slice_transverse_choose_integer_bands]: the
    finite cut assembly for Federer 4.3.11, p. 449. Use
    the finite cover of 2.2.5, p. 63, and positive
    interval length from 2.6.5, p. 117. *)
Theorem slice_transverse_choose_integer_bands :
  exists (I : {fset int}) (a b : I -> R),
    (forall i : I, val i != 0%Z /\ c (val i)-h<a i /\ a i<c (val i) /\
      c (val i)<b i /\ b i<c (val i)+h /\ G (a i) /\ G (b i)) /\
    forall x, F x -> u x != 0 -> exists i : I, u x=c (val i).
Proof.
have /andP [hh hh1] := integer_band_radius.
pose O (j : int) := [set t : real_line_metric R | mdist (c j : real_line_metric R) t<h].
pose W j := u @^-1` O j.
have hOpen j : open (W j).
  rewrite openE=> x hx.
  exact: (@hu x _ (open_nbhs_nbhs (conj (@metric_open_ball_open R (real_line_metric R) (c j) h) hx))).
have hCover : F `<=` \bigcup_(j in setT) W j.
  move=> x hx; have [j e] := @hInteger x hx.
  exists j; first exact: Logic.I.
  change (is_true (mdist (c j : real_line_metric R) (u x)<h)).
  by rewrite e mdistxx.
have [J _ hJ] := @compact_open_finite_cover X _ setT W F hF
  (fun j _=>hOpen j) hCover.
pose I := (J `\ 0%Z)%fset.
have hI0 (i : I) : val i != 0%Z.
  have hi := valP i; by rewrite /I in_fsetD1 in hi; move/andP: hi=> [].
have hLower (i : I) : exists r : R, (c (val i)-h<r /\ r<c (val i)) /\ G r.
  apply: (@integral_closure_conull_interval R G).
  - exact: hG.
  lra.
have hUpper (i : I) : exists r : R, (c (val i)<r /\ r<c (val i)+h) /\ G r.
  apply: (@integral_closure_conull_interval R G).
  - exact: hG.
  lra.
have [a hA] := choice hLower.
have [b hB] := choice hUpper.
exists I,a,b; split.
- move=> i; have [[ha ha'] hGa] := hA i; have [[hb hb'] hGb] := hB i.
  by split=> //; split=> //; split=> //; split=> //; split.
move=> x hx hx0.
have [j hj hW] := @hJ x hx.
have [k e] := @hInteger x hx.
have hNear : `|c k-c j| < h.
  change (is_true (mdist (c j : real_line_metric R) (u x)<h)) in hW.
  move: hW; rewrite e real_line_metric_distanceE.
  by rewrite -[c k-c j]opprB normrN.
have eK : k=j.
  apply: contrapT=> hNe; have hFar := @integer_band_separation k j hNe.
  by move: (le_lt_trans hFar (lt_trans hNear hh1)); rewrite ltxx.
have hj0 : j != 0%Z.
  apply/eqP=> eJ; by move: hx0; rewrite e eK eJ mulr0z eqxx.
have hjI : j \in I by rewrite /I in_fsetD1 hj0 hj.
exists (Sub j hjI); by rewrite e eK.
Qed.
End IntegerBands.
