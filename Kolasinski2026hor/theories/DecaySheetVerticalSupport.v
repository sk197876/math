(** Kolasiński, Lemma 9.18. The compression of the support of the
    vertical variation to the thin cylinder, using the standing
    cone bound. The three radii in the proof are 64s, 256s, and 512s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting Section8GradientPointwise HeightCylinderGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetVerticalSupport.
Variable R : realType.

Local Lemma radius_le_sum (a b c : R) :
  0 <= a -> 0 <= b -> 0 <= c -> c^+2 = a^+2+b^+2 -> c <= a+b.
Proof.
move=> a0 b0 c0 normsq.
have expanded : (a+b)^+2 = a^+2+b^+2+2*a*b by ring.
rewrite -(ler_sqr c0 (addr_ge0 a0 b0)) normsq expanded lerDl.
exact: mulr_ge0 (mulr_ge0 (ler0n R 2) a0) b0.
Qed.

Local Lemma normal_support_bounds (s r0 epsilon a b c : R) :
  0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  0 <= a < 64*s -> 0 <= b <= 256*s -> 0 <= c -> c^+2 = a^+2+b^+2 ->
  (c < 4*r0 -> b <= epsilon*c/4) ->
  c < 128*s /\ b <= 32*epsilon*s /\ b <= 4*s.
Proof.
move=> /andP[scale0 small] /andP[eps0 eps_max] /andP[a0 a_bound] /andP[b0 b_bound] c0 normsq height.
have power0 : 0 < (2:R)^+18 := exprn_gt0 18 (ltr0n R 2).
have s0 : 0 < s by move: scale0; rewrite -{1}(mulr0 ((2:R)^+18)) (ltr_pM2l power0).
have triangle := radius_le_sum a0 b0 c0 normsq.
have within : c < 512*s.
  have lt_sum := le_lt_trans triangle (ltr_leD a_bound b_bound).
  have coefficients : (64:R)+256 <= 512 by rewrite -natrD ler_nat.
  have final := @ler_wpM2r R s (ltW s0) _ _ coefficients.
  rewrite mulrDl in final.
  exact: lt_le_trans lt_sum final.
have scale_le : 512 <= (2:R)^+18.
  have number : (512:R) = (2:R)^+9 by rewrite !exprS expr0; ring.
  by rewrite number (ler_eXn2l (ltr1n R 2)).
have r_small : 512*s < r0 := le_lt_trans (ler_wpM2r (ltW s0) scale_le) small.
have large_ball : 512*s <= 4*r0.
  have r0_nonnegative : 0 <= r0 := ltW (lt_trans (mulr_gt0 (ltr0n R 512) s0) r_small).
  have one_le_four : (1:R) <= 4 by rewrite ler1n.
  have bound := @ler_wpM2r R r0 r0_nonnegative _ _ one_le_four.
  by rewrite mul1r in bound; exact: le_trans (ltW r_small) bound.
have height_b : b <= epsilon*c/4 := height (lt_le_trans within large_ball).
have c_quarter0 : 0 <= c/4 := divr_ge0 c0 (ler0n R 4).
have b_quarter : b <= c/4.
  have eighth : (1/8:R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
  have eps_one := le_trans eps_max eighth.
  have h := ler_wpM2r c_quarter0 eps_one.
  by move: h; rewrite mul1r mulrA; exact: le_trans height_b.
have refined : c < 128*s.
  have short := le_lt_trans triangle (ltr_leD a_bound b_quarter).
  clear -s0 short.
  lra.
have thin : b <= 32*epsilon*s.
  apply: le_trans height_b _.
  have h := ler_wpM2l (divr_ge0 eps0 (ler0n R 4)) (ltW refined).
  have eq_left : epsilon*c/4 = (epsilon/4)*c by ring.
  have eq_right : (epsilon/4)*(128*s) = 32*epsilon*s by field; rewrite ?pnatr_eq0.
  by rewrite eq_left -eq_right.
split; first exact refined.
split; first exact thin.
apply: le_trans thin _.
have eps_cmp := ler_wpM2r (ltW s0) (ler_wpM2l (ler0n R 32) eps_max).
have factor : 32*(1/8:R) = 4 by field; rewrite ?pnatr_eq0.
by rewrite factor in eps_cmp.
Qed.

Variables (k l : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (s r0 epsilon : R) (z : X n).

Theorem mk2_9_18_vertical_test_support_cylinder :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 ->
  N k (p z) < 64*s -> N l (q z) <= 256*s ->
  (N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  [ /\ N n z < 128*s, N l (q z) <= 32*epsilon*s & mk2_closed_cylinder T 0 (64*s) (4*s) z ].
Proof.
move=> frame scale tolerance base height_cap cone.
have a0 := inner_norm_nonnegative (IP k) (p z).
have b0 := inner_norm_nonnegative (IP l) (q z).
have c0 := inner_norm_nonnegative (IP n) z.
have [normsq _] := mk2_8_2_pythagoras z frame.
have [short [thin vertical]] := @normal_support_bounds s r0 epsilon (N k (p z)) (N l (q z)) (N n z)
  scale tolerance (ltac:(by rewrite a0 base)) (ltac:(by rewrite b0 height_cap)) c0 normsq cone.
have [p_norm q_norm] := mk2_8_2_projections_norms frame z.
split=> //; rewrite /mk2_closed_cylinder /mkset subr0 p_norm
  (linB (hom_eval_linear z)) hom_of_linearE q_norm.
by split; first exact: ltW base.
Qed.

Theorem mk2_9_18_vertical_test_thin_support (delta : R) :
  mk2_8_2_projections T p q -> 0 < (2:R)^+18*s < r0 -> 0 <= epsilon <= 1/8 -> epsilon <= 2*delta ->
  N k (p z) < 64*s -> N l (q z) <= 256*s ->
  (N n z < 4*r0 -> N l (q z) <= epsilon*N n z/4) ->
  mk2_closed_cylinder T 0 (64*s) (delta*(64*s)) z.
Proof.
move=> frame scale tolerance margin base cap cone.
have [_ thin _] := mk2_9_18_vertical_test_support_cylinder frame scale tolerance base cap cone.
have s0 : 0 < s.
  have power0 : 0 < (2:R)^+18 := exprn_gt0 18 (ltr0n R 2).
  by move: (andP scale).1; rewrite -{1}(mulr0 ((2:R)^+18)) (ltr_pM2l power0).
have scaled := @ler_wpM2r R s (ltW s0) _ _ (@ler_wpM2l R 32 (ler0n R 32) _ _ margin).
have factored : 32*(2*delta)*s = delta*(64*s) by ring.
rewrite factored in scaled.
have [p_norm q_norm] := mk2_8_2_projections_norms frame z.
rewrite /mk2_closed_cylinder /mkset subr0 p_norm (linB (hom_eval_linear z)) hom_of_linearE q_norm.
exact: (conj (ltW base) (le_trans thin scaled)).
Qed.

Theorem mk2_9_18_vertical_test_plateau_on_carrier :
  mk2_8_2_projections T p q -> 0 < s -> 0 < r0 ->
  mk2_closed_cylinder T 0 r0 r0 z -> N k (p z) < 64*s ->
  (N n z < 4*r0 -> N l (q z) <= N n z/4) -> N l (q z) < 128*s.
Proof.
move=> frame s0 r0_pos cylinder base cone.
have [p_norm q_norm] := mk2_8_2_projections_norms frame z.
have [within_p within_q] : N k (p z) <= r0 /\ N l (q z) <= r0.
  by move: cylinder; rewrite /mk2_closed_cylinder /mkset subr0 p_norm
    (linB (hom_eval_linear z)) hom_of_linearE q_norm.
pose a := N k (p z).
pose b := N l (q z).
pose c := N n z.
have a0 : 0 <= a := inner_norm_nonnegative (IP k) (p z).
have b0 : 0 <= b := inner_norm_nonnegative (IP l) (q z).
have c0 : 0 <= c := inner_norm_nonnegative (IP n) z.
have [pythagoras _] := mk2_8_2_pythagoras z frame.
have triangle : c <= a+b := radius_le_sum a0 b0 c0 pythagoras.
have radius := le_trans triangle (lerD within_p within_q).
have large_ball : c < 4*r0.
  apply: le_lt_trans radius _.
  have sum : r0+r0 = 2*r0 by ring.
  by rewrite sum ltr_pM2r ?ltr_nat.
have height : b <= c/4 := cone large_ball.
have four_b : 4*b <= c by move: height; rewrite ler_pdivlMr ?ltr0n // mulrC.
have three_b : 3*b <= a.
  have three_add : 3*b+b = 4*b by ring.
  rewrite -(lerD2r b) three_add.
  exact: le_trans four_b triangle.
have one_b : b <= 3*b by rewrite -{1}(mul1r b) ler_wpM2r ?ler1n.
have scale : 64*s < 128*s by rewrite ltr_pM2r ?ltr_nat.
exact: le_lt_trans (le_trans one_b three_b) (lt_trans base scale).
Qed.

End DecaySheetVerticalSupport.
