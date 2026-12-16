(** Menne (2010), proof of Lemma 3.6, pp. 381–382. Under the
    homothety taking the comparison radius to one, divide the
    variation by the dimensional power of degree k minus one
    and the tilt by the dimensional power of degree k. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic EuclideanBallVolume RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifoldSimilarity AllardVarifoldBlowup AllardFirstVariationFunctional.
From Menne2010 Require Import MultilayerStatements MultilayerHomothety MultilayerUnitBallSmallness
  MultilayerTiltMeasure ConeLowerBoundProof.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RescaledSmallness.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation U S u := (\bigcup_(x in [set` S]) B x u).
Variables (F : {fset X}) (T : projection_grassmann R n k.+1) (V : set GB -> \bar R) (t : R).
Local Notation P := (set_val T : Hom E E).
Local Notation mu := (varifold_weight V).
Local Notation variation := (@total_first_variation R n k.+1 V).
Local Notation tilt := (menne_tilt_measure T V).
Local Notation c := (t^-1).
Local Notation f := (@allard_similarity R n c 0).
Local Notation F' := (@menne_rescale_centres R n t F).
Local Notation W := (@varifold_blowup R n k.+1 V 0 c).
Local Notation power := (1-k.+1%:R^-1).
Hypothesis t0 : 0 < t.

Lemma menne_3_6_rescaled_centres_cardinal : #|`F'| = #|`F|.
Proof.
have c0 : 0 < c by rewrite invr_gt0.
rewrite /menne_rescale_centres card_imfset.
- apply: perm_size; apply: uniq_perm; [exact: enum_finmem_uniq | exact: fset_uniq |].
  by move=> x; rewrite enum_finmemE.
- exact: (can_inj (@allard_similarityK R n c 0 c0)).
Qed.

Lemma menne_3_6_rescaled_centres_slopes (s : R) :
  (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) ->
  forall x y, x \in F' -> y \in F' -> N (P (y-x)) <= s*N (y-x).
Proof.
move=> slope x y /imfsetP[a Fa equal_a] /imfsetP[b Fb equal_b]; subst x y.
have c0 : 0 < c by rewrite invr_gt0.
rewrite (@allard_similarityB R n c 0 b a) -(hom_as_linearE P (c*:(b-a))) linearZ (hom_as_linearE P (b-a)).
by rewrite !inner_normZ gtr0_norm // mulrCA ler_pM2l //; exact: slope.
Qed.

Theorem menne_3_6_rescaled_smallness (epsilon M : R) :
  is_varifold V -> 0 <= epsilon -> 0 <= M -> (mu (U F t) <= (M * t^+k.+1)%:E)%E ->
  (forall a p, a \in F -> 0 < p < t -> @menne_good_ball R k.+1 l mu variation tilt epsilon a p) ->
  forall a, a \in F' ->
    (total_first_variation W (B a 1) <= (epsilon*real_power M power)%:E)%E /\
    (menne_tilt_measure T W (B a 1) <= (epsilon*M)%:E)%E.
Proof.
move=> is_V eps0 M0 mass smallness a /imfsetP[x Fx equal]; subst a.
have c0 : 0 < c by rewrite invr_gt0.
have cr : c*t = 1 by rewrite mulVf ?gt_eqF.
have preimage_ball : f @^-1` B (f x) 1 = B x t.
  have compare (y : X) : (mdist (f x : X) (f y : X) < 1) = (mdist (x : X) y < t).
    rewrite (@allard_similarity_distance R n c 0 c0 x y).
    by rewrite -[1]cr ltr_pM2l.
  by apply/seteqP; split=> y; rewrite /preimage /metric_open_ball /mkset /= compare.
have mass_x : (mu (B x t) <= (M*t^+k.+1)%:E)%E.
  have included : B x t `<=` U F t by move=> y near; exists x.
  apply: le_trans _ mass.
  exact: (@measure_mono R X mu (allard_3_1 is_V).1 _ _ included).
have open_B := @metric_open_ball_open R X (f x) 1.
have [small_var small_tilt] := @menne_3_6_open_ball_smallness R k l T V x t epsilon (M*t^+k.+1)
  is_V t0 eps0 (mulr_ge0 M0 (exprn_ge0 _ (ltW t0))) mass_x (smallness x ^~ Fx).
split.
- apply: le_trans (@allard_blowup_open_variation R n k.+1 V 0 c (B (f x) 1) is_V c0 open_B) _.
  rewrite preimage_ball; apply: le_trans (lee_wpmul2l _ small_var) _.
    by rewrite lee_fin divr_ge0 ?exprn_ge0 ?ltW.
  rewrite -EFinM (@menne_power_scaling R k.+1 M t (ltn0Sn k) M0 t0).
  have scale := @menne_scale_identity R k.+1 c t (ltn0Sn k) cr (lt0r_neq0 c0).
  have -> : c^+k.+1/c * (epsilon * (real_power M power * t^+k)) =
    epsilon * real_power M power * (c^+k.+1/c*t^+k) by ring.
  by rewrite scale mulr1.
- rewrite (@menne_tilt_blowup R k.+1 l T V 0 c (B (f x) 1) is_V c0 open_B) preimage_ball.
  apply: le_trans (lee_wpmul2l _ small_tilt) _.
    by rewrite lee_fin exprn_ge0 ?ltW.
  rewrite -EFinM.
  have scale : c^+k.+1 * t^+k.+1 = 1 by rewrite -exprMn cr expr1n.
  have -> : c^+k.+1 * (epsilon * (M*t^+k.+1)) = epsilon*M*(c^+k.+1*t^+k.+1) by ring.
  by rewrite scale mulr1.
Qed.

End RescaledSmallness.
