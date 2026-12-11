(** Federer (1969), 4.2.29, p. 434. The exact original
    regular locus of a holomorphic set is the holomorphic
    manifold on which its distinguished orientation is defined. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import ScalarRestriction ComplexScalarSealed
  FiniteCoordinates RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormAnalyticLocal HolomorphicCoordinateNorm
  ComplexNormUP HolomorphicSubmanifoldUP HolomorphicDiffeomorphismUP
  HolomorphicDiffeomorphismRestriction HolomorphicRegularLocusUP
  HolomorphicRegularLocusSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

Section HolomorphicRegularLocusManifold.
Variable R : realType.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation NX := (@holomorphic_coordinate_norm R n).
Local Notation hNX := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IsMan := (@is_holomorphic_submanifold R CX NX hNX m).
Variables A S : set CX.
Local Notation L := (@HolomorphicRegularLocus.value R n m A S).

(** Source for [holomorphic_regular_locus_manifold]: the
    regular manifold used in the example of Federer 4.2.29,
    p. 434 comes from the original pointwise regular locus. *)
Theorem holomorphic_regular_locus_manifold : IsMan L.
Proof.
move=> a ha.
have hLaw := @HolomorphicRegularLocus.laws R n m A S.
have [haS [V [hV [haV [hVA hM]]]]] := (hLaw a).1 ha.
have hAgree : L `&` V = S `&` V.
  apply/seteqP; split.
  - move=> b [hbL hbV]; exact: conj ((hLaw b).1 hbL).1 hbV.
  move=> b [hbS hbV]; split=> //.
  apply/(hLaw b); split=> //; by exists V; split=> //; split.
have [T [C [f [g [Z [haT [hD hImage]]]]]]] := hM a (conj haS haV).
pose W := T `&` V.
pose Y := [set y | C y /\ W (g y)].
have hT := norm_analytic_domain_open (holomorphic_diffeomorphism_forward hD).1.
have hW : @open XT W := openI hT hV.
have hWI b : W b -> @norm_domain_interior R XR NX W b.
  move=> hb; apply: (@norm_domain_interior_neighbourhood R XR NX hNX W b).2.
  exact: open_nbhs_nbhs (conj hW hb).
have haWT : W a := conj (@norm_domain_interior_member R XR NX hNX T a haT) haV.
exists W, Y, f, g, Z; split; first exact: hWI a haWT.
split.
- exact: (@holomorphic_diffeomorphism_source_restriction R CX NX hNX T C
    W f g hD (fun x hx => hx.1) hWI).
have eSource : L `&` W = (S `&` V) `&` T.
  apply/seteqP; split.
  - move=> b [hbL [hbT hbV]]; split=> //.
    by rewrite -hAgree; split.
  move=> b [hSV hbT]; rewrite -hAgree in hSV.
  by split; [exact: hSV.1 | split; [exact hbT | exact: hSV.2]].
rewrite eSource hImage.
apply/seteqP; split.
- move=> b [hbZ hbC]; split=> //; split=> //.
  have hPre : (f @` ((S `&` V) `&` T)) b by rewrite hImage; split.
  have [x [hSV hxT] <-] := hPre.
  rewrite (@holomorphic_diffeomorphism_left_inverse R CX NX hNX T C f g hD
    x hxT).
  exact: conj hxT hSV.2.
by move=> b [hbZ [hbC _]]; split.
Qed.
End HolomorphicRegularLocusManifold.
