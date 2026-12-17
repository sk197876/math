(** Federer (1969), 4.3.19, p. 460. A tangent limit at a
    centre outside the boundary support has zero boundary.
    Boundary commutes with the rescaling and is continuous
    in the local flat topology of 4.3.16, pp. 455–456. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentTranslations EuclideanAdditiveGroup
  CurrentPushforwardBoundary CurrentPushforwardDataIndependence CurrentDilation DeformationTheoremDilation
  FlatCurrentsUP FlatCurrentUnion CurrentLocallyFlatBoundary
  CurrentTangentRescaling CurrentTangentLocalFlat CurrentTangentGermLimit
  LocalFlatCurrentNeighbourhood CurrentTangentSequence CurrentTangentFullLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentBoundaryVanishing.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation Range := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation Loc d := (@is_locally_flat_current R h2 n d Full hFull).
Local Notation scale d b r hr P := (@current_tangent_rescale R h2 n d b r hr P).
Local Notation Limit d b P Q := (@is_current_local_flat_limit_at_infinity R h2 n d
  (fun r hr => scale d b r hr P) Q).

(** Source for [current_tangent_rescale_boundary]: the
    rescaling commutes with boundary by the pushforward law
    of Federer 4.1.7, p. 359. *)
Lemma current_tangent_rescale_boundary b r (hr : 0 < r) (P : C m.+1) :
  bd (scale m.+1 b r hr P) = scale m b r hr (bd P).
Proof.
rewrite /current_tangent_rescale deformation_dilation_boundary.
congr (@current_dilation R h2 n m r hr _).
rewrite /current_translation_pushforward (@current_pushforward_boundary R h2 n n m
  Full Full hFull hFull P (@euclidean_translation R n (-b)) Range
  (@current_translation_smooth R n (-b)) (@current_translation_proper R h2 n m.+1 (-b) P)).
exact: current_pushforward_data_independent.
Qed.

(** Source for [current_tangent_limit_boundary_vanishes]: the
    boundary assertion in Federer 4.3.19, p. 460. Since the
    original boundary misses the centre, its rescalings have
    the zero local flat limit. *)
Theorem current_tangent_limit_boundary_vanishes (P Q : C m.+1) b :
  Loc m.+1 P -> Loc m.+1 Q -> ~ spt m (bd P) b ->
  Limit m.+1 b P Q -> bd Q = 0.
Proof.
move=> _ _ hOff hL.
have hB : Limit m b (bd P) (bd Q).
  move=> W hW hK e he.
  have [l [hl hNear]] := hL W hW hK e he.
  exists l; split=> // r hr hR.
  rewrite -current_tangent_rescale_boundary -linearB.
  exact: (@local_flat_current_near_boundary R h2 n m Full hFull W e _ (hNear r hr hR)).
have hZero : Limit m b (bd P) 0.
  apply: (@current_tangent_rescale_germ_limit R h2 n m (bd P) 0 0 b).
    by rewrite subr0.
  move=> r hr; exact: current_tangent_rescale_zero.
pose r (i : nat) : R := i.+1%:R.
have hr i : 0 < r i by rewrite /r ltr0n.
have hEscape : current_tangent_scales_escape r.
  move=> L hL0; exists (Num.bound L)=> i hi.
  apply: ltW; apply: lt_le_trans (archi_boundP (ltW hL0)) _.
  by rewrite /r ler_nat; exact: leq_trans hi (leqnSn i).
exact: (current_local_flat_sequence_limit_unique
  (current_local_flat_limit_subsequence hr hB hEscape)
  (current_local_flat_limit_subsequence hr hZero hEscape)).
Qed.
End CurrentTangentBoundaryVanishing.
