(** Federer (1969), 4.3.20, p. 460. In positive factor and
    intersection degrees, the boundary of the original
    intersection obeys the signed Leibniz formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentDegreeTransport
  CurrentLocallyFlatBoundary CurrentEuclideanLinearSmooth
  CurrentProperSupport CurrentProperSupportLinear CurrentPushforwardBoundary
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentLipschitzPushforwardBoundary FlatCurrentsUP FlatCurrentUnion
  MapSliceLocalFlat MapSliceSmoothLimit CurrentAmbientCartesianProduct
  CurrentIntersectionMaps CurrentIntersectionSigns CurrentIntersectionDefinition
  CurrentIntersectionBoundaryProducts SliceLocalLinearity SliceLocalBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionBoundaryLaw.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i k := (@current_space R h2 i (U i) (hU i) k).
Local Notation Loc i k := (@is_locally_flat_current R h2 i k (U i) (hU i)).
Local Notation bd i k := (@current_boundary R h2 i k (U i) (hU i)).
Local Notation Tr a b e := (@current_degree_transport R h2 M (U M) (hU M) a b e).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation rg := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation hf := (@current_euclidean_linear_smooth R M n f (U M) (hU M)).
Local Notation hg := (@current_euclidean_linear_smooth R n M g (U n) (hU n)).
Local Notation hfLip := (@map_slice_smooth_local_lipschitz R M n (U M) f hf).
Local Notation hgLip := (@map_slice_smooth_local_lipschitz R n M (U n) g hg).
Local Notation Raw i j := (@current_ambient_cartesian_product R h2 n n i j).
Local Notation Pair i j d e S T := (Tr (i+j)%N (d+n)%N e (Raw i j S T)).
Local Notation Int i j d e S T hPair Z J :=
  (@is_current_intersection R h2 n i j d e S T hPair Z J).

(** Source for [federer_4_3_20_intersection_boundary]:
    \(\partial(S\cap T)-S\cap(\partial T)=
    (-1)^{n-\ell}(\partial S)\cap T\), Federer (1969), 4.3.20,
    p. 460. The parity representative \(n+\ell\) names the
    printed sign. The calculation uses the original product
    boundary of 4.1.8, p. 360, the signed slice boundary of
    4.3.1, pp. 436–437, and the original diagonal boundary
    pushforward of 4.1.14, p. 371. *)
Theorem federer_4_3_20_intersection_boundary i j d
    (e : (i.+1+j.+1=d.+1+n)%N) (S : C n i.+1) (T : C n j.+1)
    (hPair : Loc M (d.+1+n)%N (Pair i.+1 j.+1 d.+1 e S T))
    (hL : Loc M (d+n)%N
      (Pair i j.+1 d (current_intersection_boundary_first_degree e) (bd n i S) T))
    (hR : Loc M (d+n)%N
      (Pair i.+1 j d (current_intersection_boundary_second_degree e) S (bd n j T)))
    (Z : C M d.+1) (J : C n d.+1)
    (ZL ZR : C M d) (JL JR : C n d) :
  Int i.+1 j.+1 d.+1 e S T hPair Z J ->
  Int i j.+1 d (current_intersection_boundary_first_degree e) (bd n i S) T hL ZL JL ->
  Int i.+1 j d (current_intersection_boundary_second_degree e) S (bd n j T) hR ZR JR ->
  bd n d J - JR = (-1:R)^+(n+j.+1) *: JL.
Proof.
move=> [hZ [_ [hJ [hpJ hJg]]]]
  [hZL [_ [hJL [hpJL hJLg]]]] [hZR [_ [hJR [hpJR hJRg]]]].
pose eL := current_intersection_boundary_first_degree e.
pose eR := current_intersection_boundary_second_degree e.
pose P := Pair i.+1 j.+1 d.+1 e S T.
pose L := Pair i j.+1 d eL (bd n i S) T.
pose V := Pair i.+1 j d eR S (bd n j T).
pose a := (-1:R)^+i.+1.
pose b := (-1:R)^+n.
pose s := (-1:R)^+((n+i.+1)*j.+1)%N.
pose sL := (-1:R)^+((n+i)*j.+1)%N.
pose sR := (-1:R)^+((n+i.+1)*j)%N.
pose t := (-1:R)^+(n+j.+1).
pose hPbd := @locally_flat_current_boundary R h2 M (d+n)%N (U M) (hU M) P hPair.
pose hA := locally_flat_current_linear_combination a hR hL.
have hW := @slice_local_boundary R h2 M n d (U M) (hU M) f hfLip
  P hPair hPbd Z 0 hZ.
have eA : a*:V+L = bd M (d+n)%N P.
  by rewrite /P (@current_intersection_product_boundary R h2 n i j d e S T) addrC.
have hZSum := @slice_local_linearity R h2 M n d (U M) (hU M) f hfLip
  a V L hR hL hA ZR ZL 0 hZR hZL.
have hZBdSum := @slice_local_at_source_congruence R h2 M n d (U M) (hU M)
  f hfLip (a*:V+L) (bd M (d+n)%N P) hA hPbd 0 (a*:ZR+ZL) eA hZSum.
have eW := @map_slice_local_at_unique R h2 M n d (U M) (hU M)
  f hfLip (bd M (d+n)%N P) hPbd 0 (b*:bd M d Z) (a*:ZR+ZL) hW hZBdSum.
have hb : b*b = 1 by rewrite -expr2 sqrr_sign.
have eZ : bd M d Z = b*:(a*:ZR+ZL).
  have hw := congr1 (fun Q => b*:Q) eW.
  by rewrite scalerA hb scale1r in hw.
have eFirst : s*b=t*sL.
  rewrite mulrC; exact: (@current_intersection_boundary_first_sign R n i j.+1).
have eSecond : (s*b)*a=sR.
  rewrite [s*b]mulrC; exact: (@current_intersection_boundary_second_sign R n i.+1 j).
pose hJbd := @locally_flat_current_boundary R h2 n d (U n) (hU n) J hJ.
pose hpJbd := @current_pushforward_boundary_proper R h2 n M d (U n) (U M)
  (hU n) J g rg hpJ.
pose hJSum := @locally_flat_current_linear_combination R h2 n d (U n) (hU n)
  t JL JR hJL hJR.
pose hpJSum := @current_proper_support_linear R h2 n M d (U n) (hU n) (U M)
  g rg t JL JR hpJL hpJR.
have eMain : bd n d J = t*:JL+JR.
  apply: (@current_intersection_diagonal_injective R h2 n d (bd n d J) (t*:JL+JR)
    hJbd hJSum hpJbd hpJSum).
  rewrite -(@current_lipschitz_pushforward_boundary R h2 n M d
    (U n) (U M) (hU n) (hU M) g rg hgLip J hJ hpJ hpJbd) hJg.
  rewrite (@current_lipschitz_pushforward_linear R h2 n M d
    (U n) (U M) (hU n) (hU M) g rg hgLip t JL JR hJL hJR hpJL hpJR hpJSum).
  rewrite hJLg hJRg (linZ (hom_linear (bd M d))) eZ.
  by rewrite !scalerA scalerDr !scalerA eSecond eFirst addrC.
by rewrite eMain addrK.
Qed.
End CurrentIntersectionBoundaryLaw.
