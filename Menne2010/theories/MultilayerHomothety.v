(** Menne (2010), proof of Lemma 3.6, pp. 381–382. Rescale
    all centres and the finite varifold by the reciprocal of the
    comparison radius. The new unit ball union has the original
    mass divided by the dimensional power of that radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasurePushforward
  MeasureScaleIntegral EuclideanBallVolume.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalVarifoldSimilarity AllardAmbientOpenRestriction AllardVarifoldBlowup.
From Menne2010 Require Import MultilayerPieceTransport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope fset_scope.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHomothety.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation U S u := (\bigcup_(x in [set` S]) B x u).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variables (t : R) (F : {fset X}) (V : set GB -> \bar R).
Hypothesis t0 : 0 < t.
Local Notation c := (t^-1).
Local Notation f := (@allard_similarity R n c 0).
Local Notation fs := (@allard_bundle_similarity R n k c 0).
Local Notation W := (@varifold_blowup R n k V 0 c).
Definition menne_rescale_centres : {fset X} := [fset f x | x in F].
Local Notation F' := menne_rescale_centres.

Lemma menne_3_6_rescale_integral : is_integral_varifold V -> (V setT < +oo)%E ->
  is_integral_varifold W.
Proof.
move=> integral_V finite.
have c0 : 0 < c by rewrite invr_gt0.
have all_x (x : E) : [set: X] (f x) <-> [set: X] x by [].
pose local := @allard_ambient_open_restrict R n k setT V.
pose moved := @allard_local_similarity R n k c 0 setT setT all_x local.
have integral_moved := @menne_3_6_similarity_piece_integral R n k setT setT c 0 c0 openT openT
  all_x V integral_V finite.
have equal : W = allard_local_to_ambient moved.
  rewrite (@allard_blowup_similarity R n k c 0 c0 V integral_V.1).
  apply: funext=> A.
  rewrite (@menne_3_6_similarity_piece_value R n k setT setT c 0 all_x V A) /measure_scale /measure_pushforward.
  by rewrite preimage_setT setIT.
by rewrite equal.
Qed.

Lemma menne_3_6_rescale_ball_union u : f @^-1` U F' u = U F (t*u).
Proof.
have c0 : 0 < c by rewrite invr_gt0.
have ts : t*c = 1 by rewrite mulfV ?gt_eqF.
have near (x y : X) : B (f x) u (f y) <-> B x (t*u) y.
  change (mdist (f x : X) (f y : X) < u <-> mdist x y < t*u).
  rewrite (@allard_similarity_distance R n c 0 c0 x y) -(ltr_pM2l t0) mulrA ts mul1r.
  by [].
apply/seteqP; split=> y.
- move=> [z in_F' close].
  change (is_true (z \in F')) in in_F'.
  move/imfsetP: in_F'=> [x Fx equal].
  subst z.
  by exists x; [exact: Fx | exact: (near x y).1 close].
- move=> [x Fx close]; exists (f x).
  + by apply/imfsetP; exists x.
  + exact: (near x y).2 close.
Qed.

Theorem menne_3_6_rescale_comparison_bounds (M D : R) :
  is_integral_varifold V -> (V setT <= (M * omega * t^+k)%:E)%E ->
  (forall p, 0 < p <= t -> ((D * omega * p^+k)%:E <= varifold_weight V (U F p))%E) ->
  is_integral_varifold W /\ (W setT <= (M * omega)%:E)%E /\
    forall p, 0 < p <= 1 -> ((D * omega * p^+k)%:E <= varifold_weight W (U F' p))%E.
Proof.
move=> integral_V mass lower.
have finite := le_lt_trans mass (ltry _).
have c0 : 0 < c by rewrite invr_gt0.
have cp0 : (0 <= (c^+k)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
have scale : c^+k * t^+k = 1 by rewrite -exprMn mulVf ?gt_eqF // expr1n.
have mass_scale a : c^+k * (a*t^+k) = a.
  by rewrite (mulrCA _ a) scale mulr1.
split; first exact: menne_3_6_rescale_integral integral_V finite.
split.
- rewrite (@allard_blowup_similarity R n k c 0 c0 V integral_V.1) /measure_scale /measure_pushforward preimage_setT.
  by move: (lee_wpmul2l cp0 mass); rewrite -EFinM mass_scale.
- move=> p /andP[p0 p1].
  have pt : 0 < (t * p) <= t.
    by rewrite mulr_gt0 // -[t in leRHS]mulr1 ler_pM2l.
  have weight A : varifold_weight W A = ((c^+k)%:E * varifold_weight V (f @^-1` A))%E.
    by rewrite !varifold_weightE (@allard_blowup_similarity R n k c 0 c0 V integral_V.1).
  rewrite weight menne_3_6_rescale_ball_union.
  have comparison := lee_wpmul2l cp0 (lower (t * p) pt).
  have scaled_lower : c^+k * (D * omega * (t * p)^+k) = D * omega * p^+k.
    rewrite exprMn.
    have -> : c^+k * (D * omega * (t^+k * p^+k)) =
        (D * omega * p^+k) * (c^+k * t^+k) by ring.
    by rewrite scale mulr1.
  by move: comparison; rewrite -EFinM scaled_lower.
Qed.

End MultilayerHomothety.
