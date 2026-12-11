(** Federer (1969), 4.1.31, p.391:
    the boundary of the characteristic
    current of the original bounded
    nonempty open set is a nonzero
    locally flat closed current, supported
    in its literal boundary. Compact
    top-degree uniqueness proves nonzeroness. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentBoundary
  CurrentBoundarySquared CurrentCompactTopUniqueness CurrentSupportGeometry
  SmoothCompactSet FlatCurrentsUP FlatCurrentBoundary FlatCurrentScalarClosure
  CurrentCharacteristicBoundarySupport EuclideanCharacteristicCurrent
  CurrentBoundedOpenCharacteristicProperties EuclideanLebesgueDimensions
  MeasureUP CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BoundedOpenBoundaryProperties.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation n:=j.+2.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Variable A:set X.
Hypothesis hA:measure_measurable (@euclidean_lebesgue_measure R n) A.
Hypothesis hOpen:@open XT A.
Hypothesis hBound:@metric_set_bounded R XT A.
Hypothesis hNonempty:exists x,A x.
Local Notation E:=(@euclidean_characteristic_current R h2 n A hA).
Local Notation T:=(@current_boundary R h2 n j.+1 Full hFull E).

(** Source for [bounded_open_characteristic_boundary_properties]:
    all actual-current premises of the
    compact submanifold constancy step in
    4.1.31, p.391. Positive boundary
    degree is explicit. Neither finite
    boundary mass, perimeter nor normality
    is a hypothesis. *)
Theorem bounded_open_characteristic_boundary_properties:
  @is_locally_flat_current R h2 n j.+1 Full hFull T /\
  @current_support R h2 n Full hFull j.+1 T `<=` (@closure XT A `\` A) /\
  @current_boundary R h2 n j Full hFull T=0 /\ T!=0.
Proof.
have [hFlat [hCompact hNonzero]]:=
  @bounded_open_characteristic_current_properties R h2 n A hA
    hOpen hBound hNonempty.
have hBoundaryFlat:@is_flat_current R h2 n j.+1 Full hFull T.
  have [K hK]:=hFlat;exists K.
  exact:(@flat_current_boundary_supported R h2 n j.+1 Full hFull K E hK).
split.
- move=>gamma.
  exact:(@flat_current_scalar_multiplier R h2 n j.+1 Full hFull
    gamma T hBoundaryFlat).
- split.
  + move=>x hx.
    have hSupport:=@euclidean_characteristic_boundary_support R h2 j.+1
      A hA x hx.
    split;first exact:hSupport.1.
    have hComplementClosed:@closed XT (~` A):=open_closedC hOpen.
    have hComplementClosure:@closure XT (~` A)= ~` A:=
      esym ((closure_id _).1 hComplementClosed).
    by move:hSupport.2;rewrite hComplementClosure.
  + split;first exact:(@current_boundary_squared R h2 n j Full hFull E).
    apply/eqP=>hZero;apply:hNonzero.
    pose K:=@smooth_compact_empty R X NX hNX Full.
    have hZeroCompact:@compact XT (@current_support R h2 n Full hFull n 0).
      apply:(@current_support_compact_bound R h2 n n Full hFull K 0).
      exact:(@current_support_zero_subset R h2 n n Full hFull K).
    have hSameBoundary:@current_boundary R h2 n j.+1 Full hFull E=
        @current_boundary R h2 n j.+1 Full hFull 0.
      by rewrite hZero (lin0 (hom_linear (@current_boundary R h2 n j.+1 Full hFull))).
    exact:(@current_compact_top_boundary_unique R h2 n j.+1 Full hFull
      E 0 hCompact hZeroCompact (erefl _) hSameBoundary).
Qed.
End BoundedOpenBoundaryProperties.
