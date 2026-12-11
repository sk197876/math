(** Giusti (2003), section 10.4, change of domain for Theorem 2.14.
    A subcube of the initial half-open cube maps into the closed
    unit ball and into a ball with radius proportional to its side. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCubeRadius
  EuclideanLebesgueDimensions InnerMetric InnerNorm CoveringFamilyUP MetricClosedBalls.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaCubeImageGeometry.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation corner := ([ffun _ : 'I_m => (-1:R)] : X).
Local Notation Root := (@giusti_calderon_zygmund_domain R m corner 2).
Local Notation S := (@giusti_jn_cube R m Root).
Local Notation Q := (@giusti_jn_cube_domain R m Root).
Local Notation mass := (@giusti_jn_cube_mass R m Root).
Variables (F : X -> X) (L : R).
Hypotheses (hL : 0 <= L) (hLip : forall x y, N (F x-F y) <= L*N (x-y))
  (hMap : forall r, 0 < r -> forall x, N (F x)<r <-> forall i, Num.norm (x i)<r).
Local Notation ball := (@metric_closed_ball R E ((0 : X) : E) (1:R)).

Lemma giusti_10_63_map_root_into_closed_ball x : Root x -> ball (F x).
Proof.
move=> hx.
rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
case: (leP (N (F x)) 1)=> // hN.
have h := (@hMap (N (F x)) (lt_trans ltr01 hN) x).2.
have hCoord i : Num.norm (x i) < N (F x).
  apply: le_lt_trans _ hN.
  rewrite ler_norml.
  have /andP[hlo hhi] := hx i.
  rewrite ffunE in hlo hhi.
  apply/andP; split; first exact hlo.
  have e : (-1:R)+2 = 1 by ring.
  rewrite e in hhi.
  exact: ltW hhi.
by move: (h hCoord); rewrite ltxx.
Qed.

Theorem giusti_10_63_cube_image_enclosing_ball (s : S) :
  exists (b : E) (r : R), ball b /\ 0 < r /\ r^+m = (1+L*Num.sqrt m%:R)^+m*mass s /\
    forall x, Q s x -> (ball `&` metric_open_ball b r) (F x).
Proof.
pose c := (proj1_sig s).1.
pose d := (proj1_sig s).2.
pose r := (1+L*Num.sqrt m%:R)*d.
have hd : 0 < d := (proj2_sig s).1.
have hc : Q s c by move=> i; rewrite lexx /= ltrDl hd.
have h1 : (1:R) <= 1+L*Num.sqrt m%:R by rewrite lerDl mulr_ge0 // sqrtr_ge0.
have hR : 0 < r := mulr_gt0 (lt_le_trans ltr01 h1) hd.
exists (F c),r; split; first exact: giusti_10_63_map_root_into_closed_ball (giusti_jn_cube_within hc).
split; first exact hR.
split; first by rewrite /r exprMn.
move=> x hx; split.
- exact: giusti_10_63_map_root_into_closed_ball (giusti_jn_cube_within hx).
have hB i : Num.norm ((x-c) i) <= d.
  rewrite !ffunE ler_norml.
  have /andP [hl hu] := hx i.
  change (is_true (c i <= x i)) in hl.
  change (is_true (x i < c i+d)) in hu.
  apply/andP; split.
  - have h0 : -d <= 0 by rewrite oppr_le0 ltW.
    apply: le_trans h0 _.
    by rewrite subr_ge0.
  lra.
have hD := @euclidean_coordinate_cube_norm_bound R m (x-c) d (ltW hd) hB.
have h := le_trans (hLip x c) (@ler_wpM2l R L hL _ _ hD).
rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
apply: le_lt_trans h _.
by rewrite /r mulrDl mul1r mulrA ltrDr.
Qed.
End StampacchiaCubeImageGeometry.
