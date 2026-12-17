(** Federer (1969), 4.3.16, p. 456: dilations whose scales
    range in a compact subinterval of the positive reals give a
    common bound in the local flat neighbourhoods. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormBoundedLinearTopology EuclideanDistributionMeasureContext TopDifferentialJetFamily
  MetricClosedBalls EuclideanNormClosedBalls
  CurrentSpaces CurrentBoundary CurrentMassBasic CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentDilation DeformationTheoremDilation
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions CurrentTangentLocalFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDilationContinuity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation Near := (@current_local_flat_near R h2 n m).
Local Notation dil p t ht := (@current_dilation R h2 n p t ht).

(** Source for [current_dilation_near_uniform]: the joint control
    on scaled residuals in Federer 4.3.16, p. 456. Use the support
    inclusion of 4.1.7, p. 359, and the exact mass powers of 4.2.8,
    p. 405, on the two rectifiable witnesses. *)
Lemma current_dilation_near_uniform (W : set XT) (delta a b : R) :
  compact (closure W) -> 0 < delta -> 0 < a ->
  exists (V : set XT) (eta : R), open V /\ compact (closure V) /\ 0 < eta /\
    forall (Q : C m) t (ht : 0 < t), a <= t -> t <= b ->
      Near V eta Q -> Near W delta (dil m t ht Q).
Proof.
move=> hW hDelta ha.
have hWI : @compact IT (closure W).
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hW.
  by rewrite image_id in hC.
have [r hr] := @compact_norm_bounded R n (closure W) hWI.
pose c := Num.max 1 r.
have hc1 : 1 <= c by rewrite /c le_max lexx.
have hc : 0 < c := lt_le_trans ltr01 hc1.
have hWc y : W y -> N y <= c.
  move=> hy; apply: le_trans (hr y (@subset_closure XT W y hy)) _.
  by rewrite /c le_max lexx orbT.
pose R0 := c/a+1.
pose V : set XT := [set x | mdist (0 : XT) x < R0].
pose J := @metric_closed_ball R XT 0 R0.
have hV : open V := @metric_open_ball_open R XT 0 R0.
have hVJ : closure V `<=` J.
  have hJ : @closed XT J := @metric_closed_ball_closed R XT 0 R0.
  have hSub : V `<=` J by move=> x hx; exact: ltW hx.
  have h := @closureS XT V J hSub.
  by rewrite -((@closure_id XT J).1 hJ) in h.
have hCV := @subclosed_compact XT (closure V) J (@closed_closure XT V)
  (@euclidean_norm_closed_ball_compact R n 0 R0) hVJ.
pose B := Num.max 1 b.
have hB1 : 1 <= B by rewrite /B le_max lexx.
have hB : 0 < B := lt_le_trans ltr01 hB1.
pose L := B^+m.+1.
have hL : 0 < L := exprn_gt0 _ hB.
exists V, (delta/L); split=> //; split=> //; split.
  exact: divr_gt0 hDelta hL.
move=> Q t ht hat htb [A [F [hA [hF [hM hSupp]]]]].
have htB : t <= B.
  apply: le_trans htb _.
  by rewrite /B le_max lexx orbT.
have hPower d : (d <= m.+1)%N -> t^+d <= L.
  move=> hd; apply: le_trans _ (ler_weXn2l hB1 hd).
  by apply: lerXn2r=> //; rewrite qualifE /= ltW.
exists (dil m t ht A), (dil m.+1 t ht F); split.
  exact: deformation_dilation_rectifiable hA.
split.
  exact: deformation_dilation_rectifiable hF.
split.
- have hStep d (T : C d) : (d <= m.+1)%N ->
      @is_rectifiable_current R h2 n Full hFull d T ->
      (M d (dil d t ht T) <= L%:E * M d T)%E.
    move=> hd hT.
    have hRep := current_finite_mass_representation (rectifiable_current_is_flat_finite_mass hT).2.
    rewrite deformation_dilation_mass //.
    apply: lee_wpmul2r; [exact: current_mass_nonnegative|by rewrite lee_fin; exact: hPower].
  apply: le_lt_trans (leeD (hStep _ A (leqnSn m) hA) (hStep _ F (leqnn _) hF)) _.
  rewrite -ge0_muleDr ?current_mass_nonnegative //.
  rewrite -(@lte_pmul2l R (L%:E)) ?lte_fin ?hL // in hM.
  by move: hM; rewrite -EFinM mulrC divfK ?gt_eqF.
- have <- : dil m t ht (Q - A - bd F) = dil m t ht Q - dil m t ht A - bd (dil m.+1 t ht F).
    have hSub (S T : C m) : dil m t ht (S-T) = dil m t ht S-dil m t ht T.
      have h := @deformation_dilation_linear R h2 n t ht m (-1) T S.
      by rewrite !scaleN1r [(-T)+S]addrC [(-dil m t ht T)+_]addrC in h.
    by rewrite !hSub deformation_dilation_boundary.
  move=> y /deformation_dilation_support [x hx eY] hy.
  apply: (@hSupp x hx).
  change (mdist (0 : XT) x < R0).
  rewrite real_norm_metric_distanceE sub0r (real_seminorm_negate hN.1).
  have hX : N x <= c/a.
    rewrite ler_pdivlMr //.
    have hT : t*N x <= c.
      by move: (hWc y hy); rewrite -eY (real_seminorm_scale hN.1) gtr0_norm.
    have hAx : a*N x <= t*N x := ler_wpM2r (real_seminorm_nonnegative hN.1 x) hat.
    rewrite mulrC; exact: le_trans hAx hT.
  apply: le_lt_trans hX _.
  by rewrite /R0 ltrDl ltr01.
Qed.
End CurrentTangentDilationContinuity.
