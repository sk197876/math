(** Federer (1969), 4.1.32, p. 393: every
    original positive-degree polyhedral chain has a
    finite positive-cell decomposition with exact mass
    additivity and pairwise lower-plane intersections.
    Distinct containing planes partition the original
    variation; their coordinate decompositions are
    assembled without changing coefficients.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom AffineSubspaceSpace RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentIntegrationCriterion CurrentMassSealed
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralNormal
  AffinePlaneCurrentRestriction PolyhedralCellDecompositionUP
  PolyhedralFinitePlaneCover PolyhedralFinitePlanePartition
  PolyhedralCommonPlaneCellDecomposition ConvexCellFiniteAssembly.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralConvexCellDecomposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation Index:=(smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) Full).

(** Source for [real_polyhedral_convex_cell_decomposition]:
    the full original positive-degree final proposition
    for real polyhedral chains in 4.1.32,
    p. 393: positive real coefficients,
    literal oriented convex cells, the exact
    current and mass sums and all
    pairwise (m-1)-plane support intersections. The
    original compact index need not be convex,
    and empty or zero input is included. *)
Theorem real_polyhedral_convex_cell_decomposition (K:Index) (T:C):
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  exists q (r:'I_q->R) (E:'I_q->C),
    @is_real_convex_cell_decomposition R h2 n j T q r E.
Proof.
move=>hPoly.
have[q0 [A [hPlane [hDistinct hCover]]]]:=
  @real_polyhedral_finite_plane_cover R h2 n j K T hPoly.
pose I0:finType:=[the finType of 'I_q0].
pose hT:=(@real_polyhedral_current_normal_support R h2 n m Full hFull K T hPoly).1.1.1.
pose P:=fun i:I0=>@affine_plane_current_restriction R h2 n m m Full hFull
  T hT (A i) (hPlane i).
pose L:=fun i:I0=>@polyhedral_affine_plane_compact_index R n m K (A i) (hPlane i).
have[hValue [hMass hPieces]]:=@real_polyhedral_finite_plane_partition R h2 n j K T
  hT I0 A hPlane hDistinct hCover hPoly.
have hPieceSupport i:@current_support R h2 n Full hFull m (P i) `<=` A i.
  move=>x hx;exact:((@real_polyhedral_current_normal_support R h2 n m Full hFull
    (L i) (P i) (hPieces i)).2 x hx).2.
pose Data:Type:={q:nat & ('I_q->R)*('I_q->C)}.
have hExists:forall i:I0,exists d:Data,
    @is_real_convex_cell_decomposition R h2 n j (P i) (tag d)
      (tagged d).1 (tagged d).2 /\
    forall k,@current_support R h2 n Full hFull m ((tagged d).2 k) `<=` A i.
  move=>i.
  have hUnion:@is_polyhedral_current R h2 n m Full hFull (P i).
    exists (L i);exact:(hPieces i).
  have[q [r [E hLaw]]]:=@real_polyhedral_common_plane_cell_decomposition_supported
    R h2 n j (A i) (hPlane i) (P i) (hPieceSupport i) hUnion.
  exists (@Tagged nat q (fun q=>(('I_q->R)*('I_q->C))%type) (r,E));exact:hLaw.
pose d:=fun i:I0=>projT1 (cid (hExists i)).
pose q:=fun i:I0=>tag (d i).
pose r:=fun i:I0=>(tagged (d i)).1.
pose E:=fun i:I0=>(tagged (d i)).2.
have hData i:@is_real_convex_cell_decomposition R h2 n j (P i) (q i) (r i) (E i) /\
    forall k,@current_support R h2 n Full hFull m (E i k) `<=` A i.
  exact:projT2 (cid (hExists i)).
have[N [index [_ hFinal]]]:=@convex_cell_finite_plane_assembly R h2 n j I0 A
  hPlane hDistinct P q r E (fun i=>(hData i).1) (fun i=>(hData i).2)
  T hValue hMass.
exists N,(fun k=>r (tag (index k)) (tagged (index k))),
  (fun k=>E (tag (index k)) (tagged (index k)));exact:hFinal.
Qed.

(** Source for [integral_polyhedral_convex_cell_decomposition]:
    the full original positive-degree final proposition
    for integral polyhedral chains in 4.1.32,
    p. 393, with positive natural-number
    coefficients. Each actual plane piece remains
    integral, and the finite assembly retains
    its coefficients without an arbitrary real
    replacement. All exact current, mass and
    lower-plane intersection clauses are retained. *)
Theorem integral_polyhedral_convex_cell_decomposition (K:Index) (T:C):
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  exists q (r:'I_q->nat) (E:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 n j T q r E.
Proof.
move=>hPoly.
have hReal:=@integral_polyhedral_current_is_polyhedral R h2 n m Full hFull K T hPoly.
have[q0 [A [hPlane [hDistinct hCover]]]]:=
  @real_polyhedral_finite_plane_cover R h2 n j K T hReal.
pose I0:finType:=[the finType of 'I_q0].
pose hT:=(@integral_polyhedral_current_normal_support R h2 n m Full hFull K T hPoly).1.1.1.
pose P:=fun i:I0=>@affine_plane_current_restriction R h2 n m m Full hFull
  T hT (A i) (hPlane i).
pose L:=fun i:I0=>@polyhedral_affine_plane_compact_index R n m K (A i) (hPlane i).
have[hValue [hMass hPieces]]:=@integral_polyhedral_finite_plane_partition R h2 n j K T
  hT I0 A hPlane hDistinct hCover hPoly.
have hPieceSupport i:@current_support R h2 n Full hFull m (P i) `<=` A i.
  move=>x hx;exact:((@integral_polyhedral_current_normal_support R h2 n m Full hFull
    (L i) (P i) (hPieces i)).2 x hx).2.
pose Data:Type:={q:nat & ('I_q->nat)*('I_q->C)}.
have hExists:forall i:I0,exists d:Data,
    @is_integral_convex_cell_decomposition R h2 n j (P i) (tag d)
      (tagged d).1 (tagged d).2 /\
    forall k,@current_support R h2 n Full hFull m ((tagged d).2 k) `<=` A i.
  move=>i.
  have hUnion:@is_integral_polyhedral_current R h2 n m Full hFull (P i).
    exists (L i);exact:(hPieces i).
  have[q [r [E hLaw]]]:=@integral_polyhedral_common_plane_cell_decomposition_supported
    R h2 n j (A i) (hPlane i) (P i) (hPieceSupport i) hUnion.
  exists (@Tagged nat q (fun q=>(('I_q->nat)*('I_q->C))%type) (r,E));exact:hLaw.
pose d:=fun i:I0=>projT1 (cid (hExists i)).
pose q:=fun i:I0=>tag (d i).
pose r:=fun i:I0=>(tagged (d i)).1.
pose E:=fun i:I0=>(tagged (d i)).2.
have hData i:@is_integral_convex_cell_decomposition R h2 n j (P i) (q i) (r i) (E i) /\
    forall k,@current_support R h2 n Full hFull m (E i k) `<=` A i.
  exact:projT2 (cid (hExists i)).
have hRealData i:@is_real_convex_cell_decomposition R h2 n j (P i) (q i)
    (fun k=>(r i k)%:R) (E i).
  case:(hData i).1=>hPositive hMember hCurrent hCellMass hPair.
  constructor.
  - move=>k;by rewrite ltr0n;exact:hPositive k.
  - exact:hMember.
  - exact:hCurrent.
  - exact:hCellMass.
  - exact:hPair.
have[N [index [_ hFinal]]]:=@convex_cell_finite_plane_assembly R h2 n j I0 A
  hPlane hDistinct P q (fun i k=>(r i k)%:R) E hRealData (fun i=>(hData i).2)
  T hValue hMass.
case:hFinal=>hPositive hMember hCurrent hCellMass hPair.
exists N,(fun k=>r (tag (index k)) (tagged (index k))),
  (fun k=>E (tag (index k)) (tagged (index k)));constructor.
- move=>k;have h:=hPositive k;by rewrite ltr0n in h.
- exact:hMember.
- exact:hCurrent.
- exact:hCellMass.
- exact:hPair.
Qed.

(** Source for [integral_polyhedral_union_convex_cell_decomposition]:
    4.1.32, p. 393, penultimate paragraph. Every integral polyhedral
    current in R^n admits the positive integral cell decomposition.
    The compact index comes from membership in the class of 4.1.22. *)
Corollary integral_polyhedral_union_convex_cell_decomposition (T:C):
  @is_integral_polyhedral_current R h2 n m Full hFull T->
  exists q (r:'I_q->nat) (E:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 n j T q r E.
Proof.
move=>[K hK];exact:(@integral_polyhedral_convex_cell_decomposition K T hK).
Qed.

(** Source for [real_polyhedral_union_convex_cell_decomposition]:
    4.1.32, p. 393, final paragraph. The same decomposition holds for
    every real polyhedral current in R^n, with positive real coefficients. *)
Corollary real_polyhedral_union_convex_cell_decomposition (T:C):
  @is_polyhedral_current R h2 n m Full hFull T->
  exists q (r:'I_q->R) (E:'I_q->C),
    @is_real_convex_cell_decomposition R h2 n j T q r E.
Proof.
move=>[K hK];exact:(@real_polyhedral_convex_cell_decomposition K T hK).
Qed.
End PolyhedralConvexCellDecomposition.
