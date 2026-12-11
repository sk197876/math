(** Federer (1969), 4.1.32, p. 393: on one
    original containing m-plane, common closed affine cuts
    give finitely many actual polyhedral pieces with exact
    current and mass sums. Work in the plane's original
    Euclidean coordinates. Prove cut nullity by the preceding
    halfspace and lower-dimensional support laws, retaining
    closed regions rather than deleting their boundaries.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AffineSubspaceSpace SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentRadonSupport NormalisedCurrentSealed
  CurrentMassSealed CurrentMeasurableRestriction CurrentRestrictionAlmostSets
  CurrentMeasurableFinitePartitionMass PolyhedralCurrentAlgebra PolyhedralNormal
  PolyhedralFiniteHalfspaces PolyhedralFiniteArrangement PolyhedralArrangementCurrent
  PolyhedralArrangementCurrentRestriction
  FiniteHalfspaceCurrentRestriction PolyhedralFiniteCurrentRestriction
  PolyhedralCutPlaneVariationNull DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralArrangementMassRefinement.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables j q:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R n).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Local Notation C:=(@current_space R h2 n Full hFull n).
Local Notation M:=(@CurrentMass.value R h2 n n Full hFull).
Local Notation Signs:=([the finType of {ffun 'I_q->bool}]).
Variable K:smooth_compact_set hNX Full.
Variable a:'I_q->Hom X R^o.
Variable c:'I_q->R.
Hypothesis hPlanes:forall i,@is_affine_subspace_dim R X j [set x|a i x=c i].
Variable T:C.
Variable hT:@is_integration_representable_current R h2 n n Full hFull T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n n Full hFull T hT).
Local Notation hBase:=(normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n n Full hFull T hT)).
Local Notation hm:=(distribution_representation_measure hBase).
Local Notation A:=(fun sign:Signs=>[set x:FT|@polyhedral_arrangement_region R n q
  (smooth_compact_carrier K) a c sign (set_val x)]).
Local Notation hA:=(fun sign:Signs=>@polyhedral_arrangement_current_measurable R h2
  n n q K a c sign T hT).
Local Notation piece:=(fun sign:Signs=>@polyhedral_arrangement_current_piece R h2
  n n q K a c sign T hT).
Local Notation b:=(fun sign:Signs=>@polyhedral_arrangement_covectors R n q a sign).
Local Notation d:=(fun sign:Signs=>@polyhedral_arrangement_bounds R q c sign).
Local Notation index:=(fun sign:Signs=>@polyhedral_finite_halfspace_index R n q
  K (b sign) (d sign)).

(** Source for [real_polyhedral_arrangement_variation_partition]:
    the actual original variation is partitioned almost
    everywhere by the common closed regions, supporting
    the exact mass sum of 4.1.32, p. 393.
    Cutting-plane nullity is proved from polyhedral membership,
    not supplied as an extra input. *)
Theorem real_polyhedral_arrangement_variation_partition:
  @polyhedral_current_subspace R h2 n n Full hFull K T->
  measure_almost_everywhere mu
    [set x|exists sign:Signs,A sign x /\forall other:Signs,A other x->other=sign].
Proof.
move=>hPoly.
have hSupport:=(@real_polyhedral_current_normal_support R h2 n n
  Full hFull K T hPoly).2.
have hInK:measure_almost_everywhere mu [set x:FT|smooth_compact_carrier K (set_val x)].
  apply:(@measure_almost_everywhere_mono R FT mu hm _ _ _
    (@current_radon_outside_support_null R h2 n n Full hFull T hT))=>x hx.
  exact:hSupport (set_val x) hx.
have hCutOff i:measure_almost_everywhere mu [set x:FT|a i (set_val x)!=c i].
  have hNull:=@real_polyhedral_cut_plane_variation_null R h2 n n j (ltnSn j)
    (a i) (c i) (hPlanes i) K T hT hPoly.
  rewrite /measure_almost_everywhere.
  have hSet:~` [set x:FT|a i (set_val x)!=c i]=[set x:FT|a i (set_val x)=c i].
    apply/seteqP;split.
    - move=>x hNot;case:(eqVneq (a i (set_val x)) (c i))=>[hEqual|hNe].
      + exact:hEqual.
      + exfalso;exact:(hNot hNe).
    - move=>x hEqual hNe.
      have hNe0:a i (set_val x)!=c i:=hNe.
      by rewrite hEqual eqxx in hNe0.
  by rewrite hSet.
have hAll:=@measure_almost_everywhere_countable R FT [the choiceType of 'I_q]
  mu hm setT (fun i=>[set x:FT|a i (set_val x)!=c i])
  (countableP _) (fun i _=>hCutOff i).
apply:(@measure_almost_everywhere_mono R FT mu hm _ _ _
  (measure_almost_everywhere_and hm hInK hAll))=>x [hx hOff].
exact:(@polyhedral_arrangement_unique_off_cuts R n q (smooth_compact_carrier K)
  a c (set_val x) hx (fun i=>hOff i Logic.I)).
Qed.

(** Source for [real_polyhedral_arrangement_mass_refinement]:
    within one original m-plane, common closed cuts
    preserve real polyhedral membership with each exact
    compact index and give the literal current and mass
    sums, supporting the final proposition of 4.1.32,
    p. 393. This supporting refinement does not yet
    identify each piece as a unit oriented convex cell. *)
Theorem real_polyhedral_arrangement_mass_refinement:
  @polyhedral_current_subspace R h2 n n Full hFull K T->
  T=\sum_(sign:Signs) piece sign /\
  M T=(\sum_(sign:Signs) M (piece sign))%E /\
  forall sign:Signs,@polyhedral_current_subspace R h2 n n Full hFull
    (index sign) (piece sign).
Proof.
move=>hPoly.
have hPartition:=real_polyhedral_arrangement_variation_partition hPoly.
have[hSum hMass]:=@current_measurable_finite_partition_mass R h2 n n Full hFull
  T hT Signs A hA hPartition.
split;first exact:hSum.
split;first exact:hMass.
move=>sign.
have hSupport:=(@real_polyhedral_current_normal_support R h2 n n
  Full hFull K T hPoly).2.
have hEqual:=@polyhedral_arrangement_piece_finite_restriction R h2 n n q
  K a c sign T hT hSupport.
rewrite hEqual.
exact:(@real_polyhedral_finite_halfspace_restriction R h2 n n q
  (b sign) (d sign) K T hPoly hT).
Qed.

(** Source for [real_polyhedral_arrangement_support_intersections]:
    the actual support intersection of two different common
    pieces lies in an original (m-1)-plane, supporting
    the last clause of 4.1.32, p. 393. The
    conclusion is affine-plane containment, not just nullity. *)
Theorem real_polyhedral_arrangement_support_intersections:
  @polyhedral_current_subspace R h2 n n Full hFull K T->
  forall s t:Signs,s!=t->exists P:set X,
    @is_affine_subspace_dim R X j P /\
    (@current_support R h2 n Full hFull n (piece s) `&`
      @current_support R h2 n Full hFull n (piece t)) `<=` P.
Proof.
move=>hPoly s t hDistinct.
have[_ [_ hPieces]]:=real_polyhedral_arrangement_mass_refinement hPoly.
have hSupport sign:@current_support R h2 n Full hFull n (piece sign) `<=`
    @polyhedral_arrangement_region R n q (smooth_compact_carrier K) a c sign.
  move=>x hx.
  have hIndex:=(@real_polyhedral_current_normal_support R h2 n n
    Full hFull (index sign) (piece sign) (hPieces sign)).2 x hx.
  by rewrite polyhedral_arrangement_region_halfspaces.
have[P [hPlane hIntersection]]:=@polyhedral_arrangement_pairwise_planes R j q
  (smooth_compact_carrier K) a c hPlanes s t hDistinct.
exists P;split;first exact:hPlane.
move=>x [hS hT0];apply:hIntersection;split.
- exact:hSupport s x hS.
- exact:hSupport t x hT0.
Qed.

(** Source for [integral_polyhedral_arrangement_mass_refinement]:
    the same original current and exact mass sums have
    integral polyhedral pieces when the input is integral,
    supporting the positive-integer final assertion of 4.1.32,
    p. 393. The literal cell-normalization step remains
    separate from this common-cut supporting theorem. *)
Theorem integral_polyhedral_arrangement_mass_refinement:
  @integral_polyhedral_current_class R h2 n n Full hFull K T->
  T=\sum_(sign:Signs) piece sign /\
  M T=(\sum_(sign:Signs) M (piece sign))%E /\
  forall sign:Signs,@integral_polyhedral_current_class R h2 n n Full hFull
    (index sign) (piece sign).
Proof.
move=>hIntegral.
have hReal:=@integral_polyhedral_current_is_polyhedral R h2 n n
  Full hFull K T hIntegral.
have[hSum [hMass _]]:=real_polyhedral_arrangement_mass_refinement hReal.
split;first exact:hSum.
split;first exact:hMass.
move=>sign.
have hSupport:=(@integral_polyhedral_current_normal_support R h2 n n
  Full hFull K T hIntegral).2.
rewrite (@polyhedral_arrangement_piece_finite_restriction R h2 n n q
  K a c sign T hT hSupport).
exact:(@integral_polyhedral_finite_halfspace_restriction R h2 n n q
  (b sign) (d sign) K T hIntegral hT).
Qed.
End PolyhedralArrangementMassRefinement.
