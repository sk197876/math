(** Federer (1969), 4.1.32, p. 393: an
    isometric affine coordinate change preserves the
    mass of each actual compact current. The
    preceding smooth pushforward mass bound of
    4.1.14, pp. 370–371, applies to an
    affine nonexpansion with constant one; the
    reverse nonexpansion proves equality.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCartesianMapPullback
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws NormDifferentialLipschitzBound
  InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanAffineSmooth EuclideanHomOperator HomSpaceTopology
  CurrentSpaces CurrentSupportGeometry CurrentMapDifferential CurrentMassSealed
  CurrentMassBasic CurrentFiniteMassRepresentation CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra
  CurrentCompactPushforwardImages CurrentSmoothPushforwardMassBound
  CurrentJoinAffineSourcePushforward CurrentCartesianMapClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactAffineNonexpandingMass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation hFullY:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variables (f:X->Y) (hF:is_affine_map f).
Hypothesis hNonexpanding:forall x y,NY (f x-f y)<=NX (x-y).
Variable T:@current_space R h2 n FullX hFullX m.
Hypothesis hCompact:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n FullX hFullX m T).
Local Notation P:=(@current_join_affine_current R h2 n nu f hF m T hCompact).

(** Source for [compact_affine_nonexpanding_mass]:
    the actual affine image does not increase
    finite mass when its map is nonexpanding,
    supporting the exact mass decomposition in
    4.1.32, p. 393. The conclusion uses
    the original smooth compact affine image and
    does not assume flatness or normality. *)
Theorem compact_affine_nonexpanding_mass:
  (@CurrentMass.value R h2 n m FullX hFullX T< +oo)%E->
  (@CurrentMass.value R h2 nu m FullY hFullY P<=
    @CurrentMass.value R h2 n m FullX hFullX T)%E.
Proof.
move=>hFinite.
have hOne:0<=(1:R):=ler01.
pose hSmooth:=@current_cartesian_factor_open_class R n nu FullX hFullX f
  (@euclidean_affine_map_smooth R n nu FullX hFullX f hF).
have hDerivative x:euclidean_operator_norm
    (@current_map_differential R n nu FullX f x)<=1.
  apply:hom_operator_norm_least;first exact:ler01.
  move=>v.
  apply:(@norm_differential_global_lipschitz_bound R X Y NX NY hNX hNY
    f x (@current_map_differential R n nu FullX f x) 1).
  - exact:(@current_map_differential_actual R n nu FullX f hSmooth x I).
  - move=>a b;rewrite mul1r;exact:hNonexpanding a b.
have hMass:=@current_smooth_pushforward_mass_bound_on_support R h2 n nu m
  FullX FullY hFullX hFullY T f (fun _ _=>I) hSmooth
  (@current_compact_map_proper R h2 n nu m FullX FullY hFullX T f
    (fun _ _=>I) (norm_class_continuous (hSmooth 0%N)) hCompact)
  (@current_finite_mass_representation R h2 n m FullX hFullX T hFinite)
  1 hOne (fun x _=>hDerivative x).
by rewrite expr1n mul1e in hMass.
Qed.
End CompactAffineNonexpandingMass.
