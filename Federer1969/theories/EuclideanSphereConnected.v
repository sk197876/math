(** Federer (1969), 4.1.31, p. 391, requires a connected
    boundary in the Gauss–Green formula. For the balls used
    in 5.2.8(1), p. 544, join points of the punctured Euclidean
    space by affine segments and project radially onto the sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  set_interval reals topology normed_module pseudometric_normed_Zmodule.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric InnerNormedTopology
  InnerUnitNormalization RealMetricBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Sphere.
Variable R : realType.
Variable n : nat.
Local Notation E := (R_n R n.+2).
Local Notation hE := (@euclidean_inner_productP R n.+2).
Local Notation M := (inner_metric_space hE).
Local Notation N := (inner_norm hE).
Local Notation D := ([set x : M | x <> 0]).

(** Source for [signed_punctured_halfspace_connected]: the segments
    supporting the connected-boundary hypothesis of Federer 4.1.31,
    p. 391. Each segment joins its endpoint to an anchor strictly on
    the chosen side of the coordinate hyperplane. *)
Local Lemma signed_punctured_halfspace_connected (i : 'I_n.+2)
    (s : R) (a : M) : 0 < s * a i ->
  @connected M [set x : M | 0 <= s * x i /\ x <> 0].
Proof.
move=> hAnchor.
pose H : set M := [set x : M | 0 <= s * x i /\ x <> 0].
pose path (x : M) (t : R^o) : M := a + t *: (x - a).
pose P (x : M) : set M := path x @` `[0,1].
have hP x : connected (P x).
  apply: connected_continuous_connected; first exact: segment_connected.
  apply: continuous_subspaceT=> t.
  apply: (@continuousD R M R^o (fun _ => a) (fun u => u *: (x - a)) t).
  - exact: cst_continuous.
  - apply: continuousZ; first by [].
    exact: cst_continuous.
have hCommon : (\bigcap_(x in H) P x) !=set0.
  exists a=> x _; exists (0 : R); last by rewrite /path scale0r addr0.
  by rewrite set_itvcc /= lexx ler01.
have hImage : H = \bigcup_(x in H) P x.
  apply/seteqP; split=> x.
  - move=> hx; exists x; first exact: hx.
    exists (1 : R); last by rewrite /path scale1r addrC subrK.
    by rewrite set_itvcc /= ler01 lexx.
  - move=> [y [hy hNonzero] [t ht <-]].
    move: ht; rewrite set_itvcc /= => /andP[ht0 ht1].
    have hFormula : path y t = (1 - t) *: a + t *: y.
      by rewrite /path scalerBr scalerBl scale1r addrA addrAC.
    case: (eqVneq t 1)=> [->|htEnd].
    + by rewrite /path scale1r addrC subrK.
    + have hLeft : 0 < (1 - t) * (s * a i).
        by rewrite mulr_gt0 // subr_gt0 lt_neqAle htEnd ht1.
      have hRight : 0 <= t * (s * y i) := mulr_ge0 ht0 hy.
      have hPos : 0 < s * path y t i.
        rewrite hFormula !ffunE mulrDr.
        change (0 < s * ((1 - t) * a i) + s * (t * y i)).
        rewrite (mulrCA s (1 - t)) (mulrCA s t).
        have hSum := ltr_leD hLeft hRight.
        by rewrite add0r in hSum.
      split; first exact: ltW hPos.
      move=> hz; by rewrite hz ffunE mulr0 ltxx in hPos.
change (connected H); rewrite hImage.
exact: bigcup_connected hCommon (fun x _ => hP x).
Qed.

(** Source for [euclidean_punctured_space_connected]: the connected
    radial parameter domain for the ball boundary in the Gauss–Green
    application of Federer 4.1.31, p. 391, to 5.2.8(1), p. 544. The
    two signed closed half-spaces, with the origin removed, share a
    nonzero second coordinate vector. *)
Theorem euclidean_punctured_space_connected : @connected M D.
Proof.
pose i : 'I_n.+2 := ord0.
pose e : M := @coordinate_basis R n.+2 i.
pose H : R -> set M := fun s => [set x : M | 0 <= s * x i /\ x <> 0].
have hPlus : connected (H 1).
  apply: (signed_punctured_halfspace_connected (a:=e)).
  by rewrite /e /coordinate_basis ffunE eqxx mulr1 ltr01.
have hMinus : connected (H (-1)).
  apply: (signed_punctured_halfspace_connected (a:=-e)).
  by rewrite /e /coordinate_basis !ffunE eqxx mulN1r opprK ltr01.
have hCommon : H 1 `&` H (-1) !=set0.
  have hOne : (1 < n.+2)%N by [].
  pose j : 'I_n.+2 := Ordinal hOne.
  have hij : i != j by [].
  pose f : M := @coordinate_basis R n.+2 j.
  have hNonzero : f <> 0.
    move=> h; have hj := congr1 (fun x : M => x j) h.
    have hBad : (1 : R) == 0.
      apply/eqP; move: hj.
      by rewrite /f /coordinate_basis !ffunE eqxx.
    by rewrite oner_eq0 in hBad.
  have hZero : f i = 0 by rewrite /f /coordinate_basis ffunE (negbTE hij).
  exists f; split; split=> //; by rewrite hZero mulr0 lexx.
have hCover : H 1 `|` H (-1) = D.
  apply/seteqP; split=> x.
  - by move=> [[_ hx]|[_ hx]].
  - move=> hx; case: (lerP 0 (x i))=> [hPos|hNeg].
    + left; split=> //; by rewrite mul1r.
    + right; split=> //; rewrite mulN1r oppr_ge0; exact: ltW hNeg.
rewrite -hCover; exact: connectedU hCommon hPlus hMinus.
Qed.

(** Source for [euclidean_sphere_connected]: the connected-boundary
    condition in Federer 4.1.31, p. 391, for each of the two balls
    used in the annular integration by parts of 5.2.8(1), p. 544.
    The positive-radius sphere is the continuous radial image of
    the punctured Euclidean space. *)
Theorem euclidean_sphere_connected (center : M) (r : R) : 0 < r ->
  @connected M [set x | mdist center x = r].
Proof.
move=> hRadius.
pose radial (x : M) : M := center + r *: inner_unit_normalization hE x.
have hNonzero x : D x -> N x != 0.
  by move=> /eqP hx; rewrite inner_norm_eq0.
have hContinuous : {within D, continuous radial}.
  apply: continuous_in_subspaceT => x hx.
  apply: (@continuousD R M M
    (fun _ => center) (fun y => r *: inner_unit_normalization hE y) x).
  - exact: cst_continuous.
  - apply: continuousZ; first exact: cst_continuous.
    rewrite /inner_unit_normalization; apply: continuousZ; last by [].
    apply: continuousV; first exact: hNonzero x (set_mem hx).
    change ({for x, continuous (fun y : M => (`|y| : R^o))}).
    exact: norm_continuous.
have hImage : radial @` D = [set x : M | mdist center x = r].
  apply/seteqP; split=> x.
  - move=> [y hy <-].
    change (mdist center (radial y) = r).
    have hPositive : 0 < N y.
      by rewrite lt_neqAle eq_sym (hNonzero y hy) inner_norm_nonnegative.
    rewrite /radial inner_metric_distanceE opprD addrA subrr add0r
      inner_normN inner_normZ (ger0_norm (ltW hRadius)).
    by rewrite inner_unit_normalization_norm // mulr1.
  - move=> hx.
    change (mdist center x = r) in hx.
    have hLength : N (x - center) = r.
      move: hx; rewrite inner_metric_distanceE -[center - x]opprB.
      by rewrite inner_normN.
    have hDiff : D (x - center).
      move=> hZero; rewrite hZero inner_norm0 in hLength.
      by rewrite -hLength ltxx in hRadius.
    exists (x - center); first exact: hDiff.
    have hRadiusNz : r != 0 by rewrite (gt_eqF hRadius).
    by rewrite /radial /inner_unit_normalization hLength scalerA
      (mulfV hRadiusNz) scale1r addrC subrK.
rewrite -hImage.
exact: connected_continuous_connected euclidean_punctured_space_connected
  hContinuous.
Qed.
End Sphere.
