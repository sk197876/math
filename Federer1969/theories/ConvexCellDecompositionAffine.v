(** Federer (1969), 4.1.32, p. 393: transfer
    a full positive-cell decomposition from Euclidean
    coordinates to its containing affine plane.
    The actual affine section and its
    nonexpanding left inverse preserve every mass;
    injectivity transports the literal lower-plane
    intersections.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCartesianMapPullback
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth AffineSubspaceSpace
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed CurrentCartesianMapClass
  CurrentJoinAffineSourcePushforward CurrentCompactPushforwardAlgebra
  CurrentCompactFiniteFamily PolyhedralConvexCellDefinitions
  PolyhedralCellDecompositionUP OrientedConvexCellGeometry OrientedConvexCellAffine
  CompactAffineSectionMass CompactAffineImageSupport AffinePlaneInjectiveImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexCellDecompositionAffine.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables v n j:nat.
Local Notation m:=j.+1.
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun (d:nat) (x:R_n R d) (_:True)=>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation CV:=(@current_space R h2 v (Full v) (hFull v) m).
Local Notation CN:=(@current_space R h2 n (Full n) (hFull n) m).
Local Notation MV:=(@CurrentMass.value R h2 v m (Full v) (hFull v)).
Local Notation MN:=(@CurrentMass.value R h2 n m (Full n) (hFull n)).
Local Notation CompactV:=(fun S:CV=>@compact (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R v)))
  (@current_support R h2 v (Full v) (hFull v) m S)).
Variables (f:R_n R v->R_n R n) (g:R_n R n->R_n R v).
Hypotheses (hF:is_affine_map f) (hG:is_affine_map g).
Hypothesis hCancel:cancel f g.
Hypothesis hFNonexpanding:forall x y,
  inner_norm (@euclidean_inner_productP R n) (f x-f y)<=
  inner_norm (@euclidean_inner_productP R v) (x-y).
Hypothesis hGNonexpanding:forall x y,
  inner_norm (@euclidean_inner_productP R v) (g x-g y)<=
  inner_norm (@euclidean_inner_productP R n) (x-y).
Variable T:CV.
Hypothesis hT:CompactV T.
Hypothesis hFinite:(MV T< +oo)%E.
Variable q:nat.
Variable S:'I_q->CV.
Hypothesis hCell:forall i,@is_oriented_convex_cell R h2 v m (S i).
Local Notation hSi:=(fun i=>(@oriented_convex_cell_normal R h2 v m (S i) (hCell i)).2).
Local Notation P:=(@current_join_affine_current R h2 v n f hF m T hT).
Local Notation E:=(fun i=>@current_join_affine_current R h2 v n f hF m (S i) (hSi i)).

(** Source for [convex_cell_decomposition_affine_section_laws]:
    retain every current, mass and lower-plane
    intersection clause of the final decomposition
    under the isometric coordinate transfer in
    4.1.32, p. 393. Empty finite
    families remain empty. The hypotheses concern
    existing compact currents and their independently
    specified literal cells. *)
Theorem convex_cell_decomposition_affine_section_laws (r:'I_q->R):
  T=\sum_i r i*:S i->
  MV T=(\sum_i (r i)%:E*MV (S i))%E->
  (forall i k,i!=k->exists A:set (R_n R v),
    @is_affine_subspace_dim R (R_n R v) j A /\
    (@current_support R h2 v (Full v) (hFull v) m (S i) `&`
     @current_support R h2 v (Full v) (hFull v) m (S k)) `<=` A)->
  (forall i,@is_oriented_convex_cell R h2 n m (E i)) /\
  P=\sum_i r i*:E i /\
  MN P=(\sum_i (r i)%:E*MN (E i))%E /\
  forall i k,i!=k->exists A:set (R_n R n),
    @is_affine_subspace_dim R (R_n R n) j A /\
    (@current_support R h2 n (Full n) (hFull n) m (E i) `&`
     @current_support R h2 n (Full n) (hFull n) m (E k)) `<=` A.
Proof.
move=>hValue hMass hPair.
have hInjective:injective f:=can_inj hCancel.
have hMassT:MN P=MV T:=@compact_affine_section_mass R h2 v n m f g hF hG
  hCancel hFNonexpanding hGNonexpanding T hT hFinite.
have hMassS i:MN (E i)=MV (S i).
  exact:(@compact_affine_section_mass R h2 v n m f g hF hG hCancel
    hFNonexpanding hGNonexpanding (S i) (hSi i)
    (@oriented_convex_cell_finite_mass R h2 v m (S i) (hCell i))).
split.
- move=>i;exact:(@oriented_convex_cell_affine_image R h2 v n m f hF
    (S i) (hSi i) (hCell i)).
split.
- pose hSmooth:=@current_cartesian_factor_open_class R v n (Full v) (hFull v) f
    (@euclidean_affine_map_smooth R v n (Full v) (hFull v) f hF).
  have hSum:CompactV (\sum_i r i*:S i) by rewrite -hValue.
  have hInput:=@current_compact_map_pushforward_congruence R h2 v n
    (Full v) (Full n) (hFull v) (hFull n) f (fun _ _=>I) hSmooth m T
    (\sum_i r i*:S i) hT hSum hValue.
  have hImageSum:=@current_compact_map_weighted_family R h2 v n (Full v) (Full n)
    (hFull v) (hFull n) m f (fun _ _=>I) hSmooth [the finType of 'I_q]
    r S hSi hSum.
  exact:eq_trans hInput hImageSum.
split.
- rewrite hMassT hMass;apply:eq_bigr=>i _;by rewrite hMassS.
- move=>i k hik;have[A [hA hIn]]:=hPair i k hik.
  exists (f @` A);split.
  + exact:(@affine_plane_injective_image R v n j f hF hInjective A hA).
  + move=>y [hEi hEk].
    have[x hx hxy]:=@current_join_affine_current_support R h2 v n f hF m
      (S i) (hSi i) y hEi.
    have[z hz hzy]:=@current_join_affine_current_support R h2 v n f hF m
      (S k) (hSi k) y hEk.
    have hSame:x=z by apply:hInjective;exact:eq_trans hxy (esym hzy).
    exists x;last exact:hxy.
    apply:hIn;split;first exact:hx.
    by rewrite hSame.
Qed.
End ConvexCellDecompositionAffine.
