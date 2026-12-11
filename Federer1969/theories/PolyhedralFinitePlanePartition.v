(** Federer (1969), 4.1.32, p. 393: group
    the original simplex chain by its distinct
    containing m-planes. Their overlaps lie in
    lower planes and have zero original
    variation. The actual plane restrictions
    therefore have the literal current and
    mass sums.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom AffineSubspaceSpace RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentIntegrationCriterion CurrentRadonSupport
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentMassSealed
  CurrentMeasurableFinitePartitionMass PolyhedralCurrentAlgebra PolyhedralNormal
  AffinePlaneCurrentRestriction PolyhedralAffinePlaneRestriction
  PolyhedralAffinePlaneVariationNull AffinePlaneIntersectionSubplane
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralFinitePlanePartition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Local Notation C:=(@current_space R h2 n Full hFull m).
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.
Variable T:C.
Hypothesis hT:@is_integration_representable_current R h2 n m Full hFull T.
Variable I:finType.
Variable A:I->set (R_n R n).
Hypothesis hPlane:forall i,@is_affine_subspace_dim R (R_n R n) m (A i).
Hypothesis hDistinct:injective A.
Hypothesis hCover:@current_support R h2 n Full hFull m T `<=`
  [set x|exists i,A i x].
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation hm:=(distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT))).
Local Notation B:=(fun i:I=>[set x:FT|A i (set_val x)]).
Local Notation hB:=(fun i=>@affine_plane_current_restriction_measurable R h2 n m m
  Full hFull T hT (A i) (hPlane i)).
Local Notation piece:=(fun i=>@affine_plane_current_restriction R h2 n m m
  Full hFull T hT (A i) (hPlane i)).
Local Notation index:=(fun i=>@polyhedral_affine_plane_compact_index R n m K (A i) (hPlane i)).

(** Source for [real_polyhedral_finite_plane_variation_partition]:
    distinct containing m-planes partition the original
    polyhedral variation almost everywhere, supporting
    the final decomposition of 4.1.32, p. 393.
    Lower-plane nullity is derived from membership;
    it is not an additional premise. *)
Theorem real_polyhedral_finite_plane_variation_partition:
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  measure_almost_everywhere mu
    [set x:FT|exists i,B i x /\forall k,B k x->k = i].
Proof.
move=>hPoly.
have hOnUnion:measure_almost_everywhere mu [set x:FT|exists i,B i x].
  apply:(@measure_almost_everywhere_mono R FT mu hm _ _ _
    (@current_radon_outside_support_null R h2 n m Full hFull T hT))=>x hx.
  exact:(@hCover (set_val x) hx).
pose P:=fun p:I*I=>[set x:FT|p.1!=p.2->~(B p.1 x /\B p.2 x)].
have hPair:forall p:I*I,measure_almost_everywhere mu (P p).
  move=>[i k];case:(eqVneq i k)=>[he|hne].
  - rewrite /measure_almost_everywhere.
    apply:(@measure_null_subset R FT mu hm _ set0 _ (measure_empty hm)).
    move=>x hx;exfalso;apply:hx=>hDifferent.
    by rewrite he eqxx in hDifferent.
  - have hDifferent:A i<>A k.
      move=>hEqual;have hIndex:i=k:=@hDistinct _ _ hEqual.
      by rewrite hIndex eqxx in hne.
    have[Q [hQ hIn]]:=@affine_plane_intersection_subplane R n j (A i) (A k)
      (hPlane i) (hPlane k) hDifferent.
    have hNull:=@real_polyhedral_lower_plane_variation_null R h2 n m j (ltnSn j)
      K Q hQ T hT hPoly.
    rewrite /measure_almost_everywhere.
    apply:(@measure_null_subset R FT mu hm _ [set x:FT|Q (set_val x)] _ hNull).
    move=>x hx;apply:hIn.
    have hBoth:B i x /\B k x.
      apply:contrapT=>hNot;apply:hx=>_;exact:hNot.
    exact:hBoth.
have hAll:=@measure_almost_everywhere_countable R FT [the choiceType of (I*I)%type]
  mu hm setT P (countableP _) (fun p _=>hPair p).
apply:(@measure_almost_everywhere_mono R FT mu hm _ _ _
  (measure_almost_everywhere_and hm hOnUnion hAll))=>x [[i hi] hOff].
exists i;split;first exact:hi.
move=>k hk;case:(eqVneq k i)=>[hSame|hDifferent];first exact:hSame.
exfalso;exact:(hOff (k,i) Logic.I hDifferent (conj hk hi)).
Qed.

(** Source for [real_polyhedral_finite_plane_partition]:
    the literal current and exact mass sums
    on distinct original containing planes, with
    each actual piece still real polyhedral
    in exactly K intersect its plane,
    supporting 4.1.32, p. 393. *)
Theorem real_polyhedral_finite_plane_partition:
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  T=\sum_i piece i /\
  @CurrentMass.value R h2 n m Full hFull T=
    (\sum_i @CurrentMass.value R h2 n m Full hFull (piece i))%E /\
  forall i,@polyhedral_current_subspace R h2 n m Full hFull (index i) (piece i).
Proof.
move=>hPoly.
have[hValue hMass]:=@current_measurable_finite_partition_mass R h2 n m Full hFull
  T hT I B hB (real_polyhedral_finite_plane_variation_partition hPoly).
split;first exact:hValue.
split;first exact:hMass.
move=>i;exact:(@real_polyhedral_affine_plane_restriction R h2 n m m
  K (A i) (hPlane i) T hT hPoly).
Qed.

(** Source for [integral_polyhedral_finite_plane_partition]:
    the original integral-chain version of the
    same exact containing-plane partition, supporting
    positive-integer cell coefficients in 4.1.32,
    p. 393. No real coefficients replace
    the actual integral pieces. *)
Theorem integral_polyhedral_finite_plane_partition:
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  T=\sum_i piece i /\
  @CurrentMass.value R h2 n m Full hFull T=
    (\sum_i @CurrentMass.value R h2 n m Full hFull (piece i))%E /\
  forall i,@integral_polyhedral_current_class R h2 n m Full hFull (index i) (piece i).
Proof.
move=>hPoly.
have[hValue [hMass _]]:=real_polyhedral_finite_plane_partition
  (@integral_polyhedral_current_is_polyhedral R h2 n m Full hFull K T hPoly).
split;first exact:hValue.
split;first exact:hMass.
move=>i;exact:(@integral_polyhedral_affine_plane_restriction R h2 n m m
  K (A i) (hPlane i) T hT hPoly).
Qed.
End PolyhedralFinitePlanePartition.
