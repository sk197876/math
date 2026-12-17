(** Federer (1969), 4.3.20, p. 460. When both factors and the
    intersection have positive degree, the slice of the product
    boundary determines either boundary intersection from the other. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentDegreeTransport
  CurrentLocallyFlatBoundary CurrentEuclideanLinearSmooth
  FlatCurrentsUP FlatCurrentUnion MapSliceLocalFlat MapSliceSmoothLimit
  CurrentAmbientCartesianProduct CurrentIntersectionMaps
  CurrentIntersectionDefinition CurrentIntersectionBoundaryProducts
  SliceLocalLinearity SliceLocalBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionBoundaryExistence.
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
Local Notation hf := (@current_euclidean_linear_smooth R M n f (U M) (hU M)).
Local Notation hfLip := (@map_slice_smooth_local_lipschitz R M n (U M) f hf).
Local Notation Raw i j := (@current_ambient_cartesian_product R h2 n n i j).
Local Notation Pair i j d e S T := (Tr (i+j)%N (d+n)%N e (Raw i j S T)).
Local Notation Int i j d e S T hPair Z J :=
  (@is_current_intersection R h2 n i j d e S T hPair Z J).
Local Notation Slice d P hP Z := (@is_map_slice_local_at R h2 M n d
  (U M) (hU M) f hfLip P hP 0 Z).

Local Lemma intersection_boundary_loc_scale k c (P : C M k) :
  Loc M k P -> Loc M k (c*:P).
Proof.
move=> hP.
have h0 : Loc M k (0 : C M k).
  by move=> gamma; rewrite linear0; exact: flat_current_zero.
have h := locally_flat_current_linear_combination c hP h0.
by rewrite addr0 in h.
Qed.

(** Source for [federer_4_3_20_intersection_boundary_exists_iff]:
    the existence implication accompanying the boundary formula
    in Federer (1969), 4.3.20, p. 460. The other boundary product
    and its slice are signed differences of the original product
    boundary and its slice with the first known boundary product
    and slice, using 4.1.12, p. 368, and 4.3.1, pp. 435–437. *)
Theorem federer_4_3_20_intersection_boundary_exists_iff i j d
    (e : (i.+1+j.+1=d.+1+n)%N)
    (S : C n i.+1) (T : C n j.+1)
    (hPair : Loc M (d.+1+n)%N (Pair i.+1 j.+1 d.+1 e S T))
    (Z : C M d.+1) (J : C n d.+1) :
  Int i.+1 j.+1 d.+1 e S T hPair Z J ->
  (exists (hL : Loc M (d+n)%N
    (Pair i j.+1 d (current_intersection_boundary_first_degree e) (bd n i S) T))
    (ZL : C M d) (JL : C n d),
    Int i j.+1 d (current_intersection_boundary_first_degree e) (bd n i S) T hL ZL JL) <->
  (exists (hR : Loc M (d+n)%N
    (Pair i.+1 j d (current_intersection_boundary_second_degree e) S (bd n j T)))
    (ZR : C M d) (JR : C n d),
    Int i.+1 j d (current_intersection_boundary_second_degree e) S (bd n j T) hR ZR JR).
Proof.
move=> [hZ [hZLoc _]].
pose eL := current_intersection_boundary_first_degree e.
pose eR := current_intersection_boundary_second_degree e.
pose P := Pair i.+1 j.+1 d.+1 e S T.
pose L := Pair i j.+1 d eL (bd n i S) T.
pose V := Pair i.+1 j d eR S (bd n j T).
pose a := (-1:R)^+i.+1.
pose b := (-1:R)^+n.
pose D := bd M (d+n)%N P.
pose W := b*:bd M d Z.
pose hPbd := @locally_flat_current_boundary R h2 M (d+n)%N (U M) (hU M) P hPair.
have hW : Slice d D hPbd W :=
  @slice_local_boundary R h2 M n d (U M) (hU M) f hfLip P hPair hPbd Z 0 hZ.
have eD : D = a*:V+L.
  by rewrite /D /P (@current_intersection_product_boundary R h2 n i j d e S T) addrC.
have hWLoc : Loc M d W.
  apply: intersection_boundary_loc_scale.
  exact: (@locally_flat_current_boundary R h2 M d (U M) (hU M) Z hZLoc).
split.
- move=> [hL [ZL [JL [hZL [hZLLoc _]]]]].
  pose B := (-1:R)*:L+D.
  pose hB := locally_flat_current_linear_combination (-1) hL hPbd.
  pose Y := (-1:R)*:ZL+W.
  have hY := @slice_local_linearity R h2 M n d (U M) (hU M) f hfLip
    (-1) L D hL hPbd hB ZL W 0 hZL hW.
  pose hScaled := @intersection_boundary_loc_scale (d+n)%N a B hB.
  have hChecked := @slice_local_scale R h2 M n d (U M) (hU M) f hfLip
    a B hB hScaled 0 Y hY.
  have ha : a*a = 1 by rewrite -expr2 sqrr_sign.
  have eB : a*:B=V.
    by rewrite /B eD scaleN1r addrCA addNr addr0 scalerA ha scale1r.
  have hR : Loc M (d+n)%N V by rewrite -eB.
  have hVR := @slice_local_at_source_congruence R h2 M n d (U M) (hU M)
    f hfLip (a*:B) V hScaled hR 0 (a*:Y) eB hChecked.
  have hYLoc : Loc M d (a*:Y).
    apply: intersection_boundary_loc_scale.
    exact: (locally_flat_current_linear_combination (-1) hZLLoc hWLoc).
  have [JR [hJR _]] := @federer_4_3_20_intersection R h2 n i.+1 j d eR
    S (bd n j T) hR (a*:Y) hVR hYLoc.
  by exists hR, (a*:Y), JR.
move=> [hR [ZR [JR [hZR [hZRLoc _]]]]].
pose B := (-a)*:V+D.
pose hB := locally_flat_current_linear_combination (-a) hR hPbd.
pose Y := (-a)*:ZR+W.
have hY := @slice_local_linearity R h2 M n d (U M) (hU M) f hfLip
  (-a) V D hR hPbd hB ZR W 0 hZR hW.
have eB : B=L by rewrite /B eD addrA -scalerDl addNr scale0r add0r.
have hL : Loc M (d+n)%N L by rewrite -eB.
have hVL := @slice_local_at_source_congruence R h2 M n d (U M) (hU M)
  f hfLip B L hB hL 0 Y eB hY.
have hYLoc : Loc M d Y := locally_flat_current_linear_combination (-a) hZRLoc hWLoc.
have [JL [hJL _]] := @federer_4_3_20_intersection R h2 n i j.+1 d eL
  (bd n i S) T hL Y hVL hYLoc.
by exists hL, Y, JL.
Qed.
End CurrentIntersectionBoundaryExistence.
