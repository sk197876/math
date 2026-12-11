(** Federer (1969), 4.1.32, p. 393: assemble
    the common-region refinement in one original
    top-dimensional coordinate plane. Exact restriction
    variation gives its current and mass partition;
    the finite original signed-unit expression gives
    each common cell's scalar multiplicity. If the
    initial weights are integers, all combined weights
    are integers.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AffineSubspaceSpace SmoothCompactSet CurrentSpaces
  CurrentIntegrationCriterion CurrentMassSealed CompactCurrentSetRestriction
  CompactPolyhedralRestrictionAlgebra EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport PolyhedralCurrentAlgebra PolyhedralNormal
  PolyhedralConvexCellDefinitions PolyhedralFiniteInequalityCurrent
  PolyhedralFiniteArrangement PolyhedralArrangementCurrent
  PolyhedralArrangementCompactRestriction PolyhedralArrangementMassRefinement
  NonzeroCovectorAffinePlane CommonPolyhedralInequalities CompactPolyhedralEnvelope
  TopPolyhedralRegionExpressions TopRegionFamilyWitnesses
  EuclideanPolyhedralRegionLaws EuclideanPolyhedralArrangementMultiplicity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopPolyhedralCommonCellFamily.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C:=(@current_space R h2 n Full hFull n).
Local Notation M:=(@CurrentMass.value R h2 n n Full hFull).
Local Notation Index:=(smooth_compact_set hNX Full).
Variable K:Index.
Variable I:finType.
Variable S:I->C.
Variable b:I->R.
Hypothesis hUnits:forall i,@is_top_polyhedral_signed_unit R h2 j K (S i).
Variable T:C.
Hypothesis hPoly:@polyhedral_current_subspace R h2 n n Full hFull K T.
Hypothesis hValue:T=\sum_i b i*:S i.

(** Source for [top_polyhedral_common_cell_family]:
    the common effective face cuts give finitely
    many original unit cells with the exact signed
    current and mass sums and lower-plane support
    intersections, supporting 4.1.32, p. 393.
    Original integer weights remain integer after
    combination. The original index K need not be
    convex, and the family and current may be empty
    or zero; all added hypotheses concern the already
    proved finite expression, not the final book
    theorem's original inputs. *)
Theorem top_polyhedral_common_cell_family:
  exists (J:finType) (E:J->C) (L:J->Index) (c:J->R),
    (forall k,@is_oriented_convex_cell R h2 n n (E k)) /\
    (forall k,@current_support R h2 n Full hFull n (E k) `<=` smooth_compact_carrier (L k)) /\
    (forall k l,k!=l->exists P:set X,@is_affine_subspace_dim R X j P /\
      (smooth_compact_carrier (L k) `&` smooth_compact_carrier (L l)) `<=` P) /\
    T=\sum_k c k*:E k /\M T=(\sum_k M (c k*:E k))%E /\
    ((forall i,exists z:int,b i=z%:~R)->forall k,exists z:int,c k=z%:~R).
Proof.
have[W [hRegion [e [hNonempty [hWK [hSigns hS]]]]]]:=
  @top_signed_unit_family_witnesses R h2 j K I S hUnits.
have[q [a [d [P [hEffective hDescription]]]]]:=
  @common_polyhedral_effective_inequalities R n I W hRegion hNonempty.
have[B [hB hKB]]:=@compact_polyhedral_region_envelope R n
  (smooth_compact_carrier K) (smooth_compact_is_compact K).
pose Base:Index:=@polyhedral_region_compact_index R n B hB.1.
have hPolyBase:@polyhedral_current_subspace R h2 n n Full hFull Base T.
  exact:(@polyhedral_current_monotone R h2 n n Full hFull K Base hKB T hPoly).
have hNormal:=(@real_polyhedral_current_normal_support R h2 n n Full hFull K T hPoly).1.
pose hT:=hNormal.1.1.
pose hPlanes:=fun k=>@nonzero_covector_successor_affine_plane R j (a k) (d k) (hEffective k).
pose Signs:finType:=[the finType of {ffun 'I_q->bool}].
pose A (s:Signs):set X:=@polyhedral_arrangement_region R n q B a d s.
pose hA (s:Signs):@is_compact_polyhedral_region R n (A s):=
  @polyhedral_arrangement_region_polyhedral R n q B a d s hB.
pose hWMeas i:=@compact_euclidean_region_measurable R n (W i) (hRegion i).1.
pose EW i:=@euclidean_fundamental_restricted_current R h2 n (W i) (hWMeas i).
pose beta i:=b i*e i.
pose Tsum:=\sum_i beta i*:EW i.
have hTsum:T=Tsum.
  rewrite hValue /Tsum;apply:eq_bigr=>i _.
  by rewrite hS scalerA.
have hTsumRep:@is_integration_representable_current R h2 n n Full hFull Tsum.
  by rewrite -hTsum.
pose E (s:Signs):C:=@euclidean_fundamental_restricted_current R h2 n (A s)
  (@compact_euclidean_region_measurable R n (A s) (hA s).1).
pose L (s:Signs):Index:=@polyhedral_region_compact_index R n (A s) (hA s).1.
pose c (s:Signs):R:=\sum_i beta i*(if pselect (A s `<=` W i) then 1 else 0).
pose Piece (s:Signs):C:=@polyhedral_arrangement_current_piece R h2 n n q
  Base a d s T hT.
have hPiece s:Piece s=c s*:E s.
  have hCompact:=@polyhedral_arrangement_compact_restriction R h2 n n q
    Base a d s T hT (hA s).1.
  have hCongruence:=@compact_polyhedral_restriction_congruence R h2 n n Full hFull
    (A s) (hA s) T Tsum hT hTsumRep hTsum.
  have hMultiplicity:=@euclidean_polyhedral_arrangement_multiplicity R h2 j q
    I B hB W hRegion hWMeas a d hEffective P hDescription beta hTsumRep s.
  exact:eq_trans hCompact (eq_trans hCongruence hMultiplicity).
have[hCurrent [hMass hPiecePoly]]:=@real_polyhedral_arrangement_mass_refinement R h2 j q
  Base a d hPlanes T hT hPolyBase.
exists Signs,E,L,c;split.
- move=>s;exact:(@euclidean_polyhedral_region_cell R h2 n (A s) (hA s)
    (@compact_euclidean_region_measurable R n (A s) (hA s).1)).
- split.
  + move=>s;exact:(@compact_euclidean_restricted_support R h2 n (A s)
      (@compact_euclidean_region_measurable R n (A s) (hA s).1) (hA s).1).
  + split.
    * move=>s t hDistinct;exact:(@polyhedral_arrangement_pairwise_planes R j q
        B a d hPlanes s t hDistinct).
    * split.
      -- apply:(eq_trans hCurrent);apply:eq_bigr=>s _;exact:hPiece s.
      -- split.
         ++ apply:(eq_trans hMass);apply:eq_bigr=>s _;exact:(congr1 M (hPiece s)).
         ++ move=>hInteger.
            have hBeta i:exists z:int,beta i=z%:~R.
              have[z hz]:=hInteger i.
              case:(hSigns i)=>he.
              ** exists z;by rewrite /beta hz he mulr1.
              ** exists (-z)%R;by rewrite /beta hz he mulrN1 rmorphN.
            have[z hZ]:=choice hBeta.
            move=>s;exists (\sum_i if pselect (A s `<=` W i) then z i else 0)%R.
            rewrite rmorph_sum /c;apply:eq_bigr=>i _.
            case:(pselect (A s `<=` W i))=>hSide;by rewrite ?mulr1 ?mulr0 ?rmorph0 ?hZ.
Qed.
End TopPolyhedralCommonCellFamily.
