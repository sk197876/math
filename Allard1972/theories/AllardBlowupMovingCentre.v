(** Allard (1972), proof of 6.4, p. 458.
    At any fixed dilation the weak approximation can be made
    uniform over a sufficiently small neighbourhood of its centre.
    The approximating measures may be the zero extensions from a
    relatively compact open neighbourhood of the centre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact CompactUniformContinuity
  CompactMetricBounded CompactSetDistanceProfile
  CompactSupportFunctionUP DaniellSpacePushforward HomeomorphismUP EquivariantPushforward
  MeasureUP MeasureBasic RadonMeasureUP ExtendedRealBounds FiniteMeasureAlmostUniformIntegral
  MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardVarifoldBlowup AllardLocalVarifoldSimilarity AllardVarifoldTangents.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BlowupMovingCentre.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation KC := (@compactly_supported_continuous_functions R GB).
Local Notation WS := (allard_weak_space R GB).
Local Notation F c a := (@allard_bundle_similarity R n k c a).

Local Lemma allard_bundle_compact_test_modulus (phi : GB -> R) e :
  KC phi -> 0 < e -> exists2 d, 0 < d & forall z w, mdist z w < d -> `|phi z-phi w| < e.
Proof.
move=> compact_phi e0.
pose S := real_function_support phi.
have compact_bases : compact (pi @` S).
  exact: (continuous_compact (continuous_subspaceT (@grassmann_bundle_point_continuous R n k)) compact_phi.2).
have [b radius_bound] : exists b, pi @` S `<=` metric_closed_ball (0:X) b.
  case: (pselect (pi @` S !=set0))=> [nonempty|empty].
  - pose bases : compact_metric_set X := exist _ (pi @` S) (mem_set (conj compact_bases nonempty)).
    have [b [_ bound]] := compact_metric_set_ball_bound bases (0:X).
    by exists b.
  - by exists 1=> x hx; exfalso; apply: empty; exists x.
pose K := pi @^-1` metric_closed_ball (0:X) (b+1).
have compact_K : compact K := @grassmann_bundle_point_proper R n k _
  (@euclidean_closed_metric_ball_compact R n 0 (b+1)).
have near_support z w : S z -> mdist z w < 1 -> K w.
  move=> Hz close.
  have bound := radius_bound (pi z) (imageP pi Hz).
  have base_close : mdist (pi z) (pi w) < 1.
    apply: le_lt_trans _ close.
    by rewrite grassmann_bundle_distanceE le_max lexx.
  apply: le_trans (metric_triangle (0:X) (pi z) (pi w)) _.
  exact: lerD bound (ltW base_close).
have local z : K z -> forall t : R, 0 < t -> exists d : R, 0 < d /\
    forall w, K w -> mdist z w < d -> mdist (phi z : real_line_metric R) (phi w) < t.
  move=> _ t t0.
  pose B := @metric_open_ball R (real_line_metric R) (phi z) t.
  have open_pre : open (phi @^-1` B).
    exact: ((continuousP phi).1 compact_phi.1 B (@metric_open_ball_open R (real_line_metric R) (phi z) t)).
  have at_z : (phi @^-1` B) z by change (mdist (phi z : real_line_metric R) (phi z) < t); rewrite mdistxx.
  have [d d0 close] := (metricType_numDomainType.nbhs_mdistP z _).1 (open_nbhs_nbhs (conj open_pre at_z)).
  by exists d; split=> // w _ near_z; exact: close w near_z.
have [d [d0 uniform]] := @compact_uniform_continuity R GB (real_line_metric R) K phi compact_K local e e0.
exists (Num.min d 1); first by rewrite lt_min d0 ltr01.
move=> z w; rewrite lt_min=> /andP [close_d close_1].
have close_1' : mdist w z < 1 by rewrite metric_sym.
have self_small (x : GB) : mdist x x < (1:R) by rewrite mdistxx ltr01.
have both : S z \/ S w -> K z /\ K w.
  case=> H; split.
  - exact: (@near_support z z H (self_small z)).
  - exact: (@near_support z w H close_1).
  - exact: (@near_support w z H close_1').
  - exact: (@near_support w w H (self_small w)).
case: (pselect (S z \/ S w))=> [H|H].
- have [Kz Kw] := both H; exact: uniform z w Kz Kw close_d.
- by rewrite (real_function_zero_off_support (fun hz => H (or_introl hz)))
    (real_function_zero_off_support (fun hw => H (or_intror hw))) subrr normr0.
Qed.

Variables (V_ : nat -> WS) (V : WS) (a : X) (c M : R).

Theorem allard_6_4_blowup_moving_centre :
  0 < c -> 0 <= M -> (forall i, is_varifold (V_ i)) -> is_varifold V ->
  (forall i, (V_ i setT <= M%:E)%E) -> V_ @ \oo --> V ->
  forall O : set WS, nbhs (varifold_blowup V a c : WS) O ->
  exists N (e : R), 0 < e /\ forall i y, (N <= i)%N -> mdist a y < e -> O (varifold_blowup (V_ i) y c).
Proof.
move=> c0 M0 is_V_ is_V mass_bound weak O near_O.
have estimates phi : KC phi -> forall b : R, 0 < b ->
  exists N (e : R), 0 < e /\ forall i y, (N <= i)%N -> mdist a y < e ->
    `|radon_value (varifold_blowup (V_ i) y c) phi - radon_value (varifold_blowup V a c) phi| < b.
  move=> compact_phi b b0.
  pose q := b / (2*c^+k).
  have power0 : 0 < c^+k := exprn_gt0 k c0.
  have q0 : 0 < q by rewrite /q divr_gt0 ?mulr_gt0 ?ltr0n.
  have compact_pull y : KC (phi \o F c y).
    have homeo := @allard_bundle_similarity_homeomorphism R n k c y c0.
    exact: (@compactly_supported_compose R GB GB _ (homeomorphism_continuous homeo)
      (homeomorphism_with_inverse_proper homeo) phi compact_phi).
  have weak_test := (allard_2_6_2_b V_ V).1 weak _ (compact_pull a).
  have /(@cvgrPdist_lt R R^o) close_test := weak_test.
  have [N _ hN] := close_test q q0.
  have eps0 : 0 < q/(M+1) by rewrite divr_gt0 //; lra.
  have [d d0 modulus] := allard_bundle_compact_test_modulus compact_phi eps0.
  exists N, (d/c); split; first by rewrite divr_gt0.
  move=> i y Ni close_y.
  have bound z : `|(phi \o F c y) z-(phi \o F c a) z| <= q/(M+1).
    apply: ltW; apply: modulus.
    rewrite grassmann_bundle_distanceE /= mdistxx max_l ?mdist_ge0 //.
    rewrite inner_metric_distanceE /allard_similarity -scalerBr inner_normZ (gtr0_norm c0).
    have -> : (z.1-y)-(z.1-a) = a-y.
      by rewrite addrC opprB subrKA.
    by move: close_y; rewrite inner_metric_distanceE ltr_pdivlMr // mulrC.
  have measure_i := varifold_measure (is_V_ i).
  have radon_i := varifold_radon (is_V_ i).
  have [mi mass_i] : exists mi : R, V_ i setT = mi%:E.
    have finite : V_ i setT \is a fin_num.
      rewrite (ge0_fin_numE (measure_nonnegative measure_i _)); exact: le_lt_trans (mass_bound i) (ltry _).
    exists (fine (V_ i setT)); by rewrite fineK.
  have mi_M : mi <= M by move: (mass_bound i); rewrite mass_i lee_fin.
  have integral_y := radon_value_integral measure_i radon_i (compact_pull y).
  have integral_a := radon_value_integral measure_i radon_i (compact_pull a).
  have pointwise_bound : measure_almost_everywhere (V_ i)
      [set z : GB | `|(phi \o F c y) z-(phi \o F c a) z| <= q/(M+1)].
    by apply: (measure_almost_everywhere_mono measure_i _ (measure_almost_everywhere_true measure_i))=> z _; exact: bound.
  have equalled := @finite_measure_almost_uniform_integral_error R GB (V_ i) measure_i
    mi (phi \o F c y) (phi \o F c a) _ _ _ mass_i integral_y integral_a
    pointwise_bound.
  have changed : `|radon_value (V_ i) (phi \o F c y) - radon_value (V_ i) (phi \o F c a)| < q.
    apply: le_lt_trans equalled _.
    have h := ler_wpM2l (ltW eps0) mi_M.
    have M1 : 0 < M+1 by lra.
    have cancelled : q/(M+1)*(M+1) = q by rewrite divfK ?gt_eqF.
    lra.
  rewrite (varifold_blowup_radon_value y (is_V_ i) c0 compact_phi)
    (varifold_blowup_radon_value a is_V c0 compact_phi) -mulrBr normrM (gtr0_norm power0).
  have fixed := hN i Ni.
  move: fixed; rewrite distrC=> fixed.
  have total : `|radon_value (V_ i) (phi \o F c y) - radon_value V (phi \o F c a)| < q+q.
    have add_difference : radon_value (V_ i) (phi \o F c y) - radon_value V (phi \o F c a) =
      (radon_value (V_ i) (phi \o F c y) - radon_value (V_ i) (phi \o F c a)) +
      (radon_value (V_ i) (phi \o F c a) - radon_value V (phi \o F c a)) by rewrite addrA subrK.
    rewrite add_difference.
    apply: le_lt_trans (ler_normD _ _) _.
    exact: ltrD changed fixed.
  change (c^+k * `|radon_value (V_ i) (phi \o F c y) - radon_value V (phi \o F c a)| < b).
  have equality : c^+k*(q+q) = b.
    have double : q+q = 2*q by rewrite mulr_natl mulr2n.
    rewrite double (mulrA (c^+k) 2 q) (mulrC (c^+k) 2) (mulrC (2*c^+k) q) /q divfK //.
    by rewrite mulf_neq0 ?gt_eqF ?ltr0n.
  by rewrite -equality (ltr_pM2l power0).
move: near_O; rewrite nbhsE=> -[G [open_G inside_G] G_O].
have [s [compact_s [centre_s s_G]]] := (@allard_2_6_2_weak_topology R GB G).1 open_G _ inside_G.
have applies (t : seq ((GB -> R) * R * R)) :
  (forall f, f \in t -> KC f.1.1) ->
  (forall f, f \in t -> allard_weak_strip f.1.1 f.1.2 f.2 (varifold_blowup V a c)) ->
  exists N (e : R), 0 < e /\ forall i y, (N <= i)%N -> mdist a y < e ->
    forall f, f \in t -> allard_weak_strip f.1.1 f.1.2 f.2 (varifold_blowup (V_ i) y c).
  elim: t=> [|f t IH] compact_t inside_t.
    by exists 0%N, 1; split=> // i y _ _ g; rewrite in_nil.
  have compact_f := compact_t f (mem_head f t).
  have [lo hi] := inside_t f (mem_head f t).
  pose value := radon_value (varifold_blowup V a c) f.1.1.
  pose margin := Num.min (value-f.1.2) (f.2-value).
  have margin0 : 0 < margin by rewrite /margin lt_min !subr_gt0 lo hi.
  have [N [e [e0 all_f]]] := estimates f.1.1 compact_f margin margin0.
  have tail_member p : p \in t -> p \in f :: t.
    by move=> member; rewrite in_cons member orbT.
  have [N' [e' [e'0 all_t]]] := IH
    (fun p h => compact_t p (tail_member p h)) (fun p h => inside_t p (tail_member p h)).
  exists (maxn N N'), (Num.min e e'); split; first by rewrite lt_min e0 e'0.
  move=> i y; rewrite geq_max lt_min=> /andP [Ni N'i] /andP [near_e near_e'] p.
  rewrite in_cons=> /orP [/eqP ->|pt]; last exact: all_t i y N'i near_e' p pt.
  move: (all_f i y Ni near_e); rewrite ltr_norml=> /andP [below above].
  have left : margin <= value-f.1.2 by rewrite /margin ge_min lexx.
  have right : margin <= f.2-value by rewrite /margin ge_min lexx orbT.
  pose shifted := radon_value (varifold_blowup (V_ i) y c) f.1.1.
  change (is_true (-margin < shifted-value)) in below.
  change (is_true (shifted-value < margin)) in above.
  change (f.1.2 < shifted /\ shifted < f.2).
  by split; lra.
have [N [e [e0 observe]]] := applies s compact_s centre_s.
exists N, e; split=> // i y Ni close_y.
apply: G_O; exact: s_G _ (observe i y Ni close_y).
Qed.

End BlowupMovingCentre.
