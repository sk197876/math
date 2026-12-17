(** Federer (1969), 4.3.20, pp. 460–461. The reversed product
    has the original signed zero slice. The factors contributing
    to the sign are the Cartesian interchange of 4.1.8, p. 361,
    and negation of the target of the difference map. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanCartesianSwapLinear CurrentSpaces CurrentSupportGeometry CurrentDilation
  CurrentEuclideanLinearSmooth CurrentPushforwardSealed CurrentDegreeTransport CurrentDegreeTransportComposition
  CurrentProperMapTransport CurrentAmbientCartesianProduct CurrentAmbientProperProductSwap
  FlatCurrentsUP FlatCurrentUnion MapSliceDefinition MapSliceLocalFlat MapSliceSmoothLimit SliceLocalFibreSupport
  SliceLocalLinearity SliceLocalIsometricCovariance CurrentIntersectionMaps CurrentIntersectionSwapMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSwapSlices.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k l d : nat.
Variable e : (k+l=d+n)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation Loc i j := (@is_locally_flat_current R h2 i j (Full i) (hFull i)).
Local Notation Tr j b eb := (@current_degree_transport R h2 M (Full M) (hFull M) j b eb).
Local Notation f := (@current_intersection_difference R n).
Local Notation G := (@euclidean_cartesian_swap_map R n n).
Local Notation H := (@current_dilation_map R n (-1)).
Local Notation hG := (@euclidean_cartesian_swap_smooth R n n (Full M) (hFull M)).
Local Notation hf := (@current_euclidean_linear_smooth R M n f (Full M) (hFull M)).
Local Notation lp i j F hF := (@map_slice_smooth_local_lipschitz R i j (Full i) F hF).
Local Notation hGP j Z := (@current_ambient_swap_support_proper R h2 n n j Z).
Local Notation Push j Z := (@CurrentPushforward.value R h2 M M j (Full M) (Full M)
  (hFull M) (hFull M) Z G (Range M) hG (hGP j Z)).
Local Notation At T hT := (@is_map_slice_local_at R h2 M n d (Full M) (hFull M) f (lp M n f hf) T hT).
Local Notation sg j := ((-1:R)^+j).
Local Notation e' := (eq_trans (addnC l k) e).
Local Notation P S T := (Tr (k+l)%N (d+n)%N e (@current_ambient_cartesian_product R h2 n n k l S T)).
Local Notation Q T S := (Tr (l+k)%N (d+n)%N e' (@current_ambient_cartesian_product R h2 n n l k T S)).

Local Lemma intersection_swap_product (S : C n k) (T : C n l) :
  Push (d+n)%N (P S T) = sg (k * l)%N *: Q T S.
Proof.
pose P0 := @current_ambient_cartesian_product R h2 n n k l S T.
have e0 := @current_ambient_proper_product_swap R h2 n n k l S T.
have e1 := congr1 (Tr (l+k)%N (d+n)%N e') e0.
rewrite current_degree_transport_composition (linZ (hom_linear (Tr (l+k)%N (d+n)%N e'))) in e1.
rewrite (eq_irrelevance (eq_trans (addnC k l) e') e) in e1.
have eP := @current_proper_map_degree_transport R h2 M M (Full M) (Full M) (hFull M) (hFull M)
  G (Range M) hG (k+l)%N (d+n)%N e P0 (hGP (k+l)%N P0) (hGP (d+n)%N (P S T)).
exact: (eq_trans (esym eP) e1).
Qed.

(** Source for [current_intersection_swap_slices]: the reversed
    zero slice in Federer 4.3.20, pp. 460–461. *)
Theorem current_intersection_swap_slices (S : C n k) (T : C n l)
    (hP : Loc M (d+n) (P S T)) (hQ : Loc M (d+n) (Q T S)) (Z : C M d) :
  At (P S T) hP 0 Z -> Loc M d Z -> At (Q T S) hQ 0 ((sg (k * l+n)%N) *: Z).
Proof.
move=> hZ hZL.
pose c := sg (k * l)%N.
have h0 : Loc M (d+n) (0 : C M (d+n)) by move=> a; rewrite linear0; exact: flat_current_zero.
have hcQ : Loc M (d+n) (c*:Q T S).
  have h := @locally_flat_current_linear_combination R h2 M (d+n) (Full M) (hFull M) c (Q T S) 0 hQ h0.
  by rewrite addr0 in h.
have hImage := @intersection_swap_product S T.
have h := @slice_local_isometric_covariance R h2 M n d G hG (lp M M G hG)
  (@current_ambient_swap_whole_proper R n n) (@current_ambient_swap_support_proper R h2 n n)
  H H (@intersection_reflection_lip R n) (@intersection_reflection_inverse R n) (@intersection_reflection_inverse R n)
  (@intersection_reflection_distance R n) (sg n) (@intersection_reflection_sign R n)
  f f (lp M n f hf) (lp M n f hf) (@intersection_swap_difference R n)
  (P S T) (c*:Q T S) hP hcQ hImage 0 Z hZ.
have hK w : @current_support R h2 M (Full M) (hFull M) d Z w -> f w=0.
  move=> hw; exact: ((@slice_local_fibre_support R h2 M n d f (lp M n f hf) (P S T) hP 0 Z hZ) w hw).1.
rewrite (intersection_swap_supported_slice hZL hK) current_dilation_mapE scaler0 in h.
have ec : c*c = 1 by rewrite /c -expr2 sqrr_sign.
have hRev : Loc M (d+n) (c*:(c*:Q T S)) by rewrite scalerA ec scale1r.
have hRe := @slice_local_scale R h2 M n d (Full M) (hFull M) f (lp M n f hf) c
  (c*:Q T S) hcQ hRev 0 (sg n *: Z) h.
have eZ : c*:(sg n *:Z) = sg (k * l+n)%N *: Z by rewrite scalerA /c -exprD.
rewrite eZ in hRe.
have eQ : c*:(c*:Q T S) = Q T S by rewrite scalerA ec scale1r.
exact: (@slice_local_at_source_congruence R h2 M n d (Full M) (hFull M) f (lp M n f hf)
  (c*:(c*:Q T S)) (Q T S) hRev hQ 0 _ eQ hRe).
Qed.
End CurrentIntersectionSwapSlices.
