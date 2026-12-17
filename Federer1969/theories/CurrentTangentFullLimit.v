(** Federer (1969), 4.3.16, p. 457. A local flat limit as
    all positive scales tend to infinity is a cone and is the
    unique oriented tangent cone at the chosen point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CurrentSpaces IntegralCurrentClassesUP CurrentDilation
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentOrientedCone
  CurrentTangentSequence CurrentTangentScaleComposition CurrentTangentDilationContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentFullLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Loc := (@is_locally_integral_flat_current R h2 n Full hFull m).
Local Notation Dil t ht T := (@current_dilation R h2 n m t ht T).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation Seq := (@is_current_local_flat_sequence_limit R h2 n m).
Local Notation Inf := (@is_current_local_flat_limit_at_infinity R h2 n m).
Local Notation Cone := (@is_oriented_current_cone R h2 n m).
Local Notation Tan := (@is_oriented_tangent_cone R h2 n m).

(** Source for [current_local_flat_limit_subsequence]: passing from
    the limit along all positive scales to any escaping sequence
    in Federer 4.3.16, p. 457. *)
Lemma current_local_flat_limit_subsequence F Q (r : nat -> R) (hr : forall j, 0 < r j) :
  Inf F Q -> current_tangent_scales_escape r -> Seq (fun j => F (r j) (hr j)) Q.
Proof.
move=> hLimit hScales W hW hC delta hd.
have [L [hL hNear]] := hLimit W hW hC delta hd.
have [J hJ] := hScales L hL.
exists J=> j hj; exact: hNear _ _ (hJ j hj).
Qed.

(** Source for [current_local_flat_sequence_limit_dilation]: continuous
    dilation in Federer 4.3.16, pp. 456–457. A constant positive scale
    satisfies the uniform neighbourhood bound. *)
Lemma current_local_flat_sequence_limit_dilation f Q s (hs : 0 < s) :
  Seq f Q -> Seq (fun j => Dil s hs (f j)) (Dil s hs Q).
Proof.
move=> hSeq W hW hC delta hd.
have [V [eta [hV [hVC [he hNear]]]]] :=
  @current_dilation_near_uniform R h2 n m W delta s s hC hd hs.
have [J hJ] := hSeq V hV hVC eta he.
exists J=> j hj.
have h := hNear (f j-Q) s hs (lexx s) (lexx s) (hJ j hj).
by rewrite current_dilation_subtract in h.
Qed.

(** Source for [current_tangent_natural_scales]: positive natural
    scales escape to infinity in the sense of Federer 4.3.16, p. 456. *)
Local Lemma current_tangent_natural_scales :
  current_tangent_scales_escape (fun i : nat => (i.+1%:R : R)).
Proof.
move=> L hL.
exists (Num.bound L)=> i hi.
apply: ltW; apply: lt_le_trans (archi_boundP (ltW hL)) _.
by rewrite ler_nat; exact: leq_trans hi (leqnSn i).
Qed.

(** Source for [federer_4_3_16_full_limit_cone]: the argument
    on p. 457 of Federer 4.3.16, dilating a local flat limit at
    infinity by a fixed positive scalar. *)
Theorem federer_4_3_16_full_limit_cone (T Q : C) (x : X) :
  Inf (fun r hr => Rescale x r hr T) Q -> Cone Q.
Proof.
move=> hLimit s hs.
pose r (i : nat) : R := i.+1%:R.
have hr i : 0 < r i by rewrite /r ltr0n.
pose z i := s*r i.
have hz i : 0 < z i := mulr_gt0 hs (hr i).
have hZ : current_tangent_scales_escape z.
  move=> L hL.
  have [J hJ] := @current_tangent_natural_scales (L/s) (divr_gt0 hL hs).
  exists J=> j hj; rewrite /z mulrC -ler_pdivrMr //.
  exact: hJ.
have hR := current_local_flat_limit_subsequence hr hLimit current_tangent_natural_scales.
have hZ' := current_local_flat_limit_subsequence hz hLimit hZ.
have hD := current_local_flat_sequence_limit_dilation hs hR.
apply: (current_local_flat_sequence_limit_unique _ hZ').
have hEq i : Dil s hs (Rescale x (r i) (hr i) T) = Rescale x (z i) (hz i) T.
  rewrite /current_tangent_rescale current_dilation_compose /z.
  by rewrite (Prop_irrelevance (mulr_gt0 hs (hr i)) (hz i)).
by have he := funext hEq; rewrite he in hD.
Qed.

(** Source for [federer_4_3_16_full_limit_unique]: the unique
    oriented tangent cone in Federer 4.3.16, p. 457. *)
Theorem federer_4_3_16_full_limit_unique (T Q : C) (x : X) :
  Loc T -> Loc Q -> Inf (fun r hr => Rescale x r hr T) Q ->
  Tan T x Q /\ forall P : C, Tan T x P -> P = Q.
Proof.
move=> hT hQ hLimit; split.
- split=> //; split=> //; split.
    exact: federer_4_3_16_full_limit_cone hLimit.
  pose r (i : nat) : R := i.+1%:R.
  have hr i : 0 < r i by rewrite /r ltr0n.
  exists r, hr; split; first exact: current_tangent_natural_scales.
  exact: current_local_flat_limit_subsequence hr hLimit current_tangent_natural_scales.
- move=> P [_ [_ [_ [r [hr [hEscape hP]]]]]].
  exact: (current_local_flat_sequence_limit_unique hP
    (current_local_flat_limit_subsequence hr hLimit hEscape)).
Qed.
End CurrentTangentFullLimit.
