(** Giusti (2003), §10.3, 10.34–10.35.
    Compose the translation and positive homothety of a
    compact test and identify its original first derivative. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialChain NormDifferentialLocal NormOpenDomainLaws NormRegularityOperations NormRegularity
  NormAffineDilationDifferentials ContinuousMultilinearSealed EllipticSystemForms EllipticTestExtension
  CurrentMapDifferential EuclideanAffineImageGeometry.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorAffineSystemTest.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation D U phi := (@current_map_differential R m k U phi).
Variables (U W : set E) (b : X) (r : R).
Hypotheses (hr : r != 0) (hW : forall x, W x -> norm_domain_interior NX W x).
Local Notation f x := (b+r*:x).
Local Notation g y := (-(r^-1*:b)+r^-1*:y).
Hypothesis hPass : forall x, W x <-> U (f x).

Theorem giusti_10_35_affine_compact_test (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  is_elliptic_system_test W (fun x => theta (f x)) /\
  (forall x, W x -> D W (fun y => theta (f y)) x = r*:D U theta (f x)).
Proof.
move=> hT.
have [hSmooth _] := @elliptic_test_restricted_gradient R m k U theta hT.
have hAll := (@elliptic_test_whole_extension R m k U theta hT).1.
have ef : (fun x : X => r*:x+b) = (fun x => f x) by apply: funext=> x; rewrite addrC.
have hComp := @norm_class_infinity_affine_dilation R X Y NX NY GX GY (fun j => Z j) (fun j => ev j)
  (fun j => ZN j) (fun j => hZ j) theta r b hAll.
have eComp : (fun x : X => theta (r*:x+b)) = (fun x : X => theta (f x)).
  by apply: funext=> x; rewrite addrC.
rewrite eComp in hComp.
have hGF x : g (f x)=x.
  by rewrite scalerDr scalerA mulVf // scale1r addrA addNr add0r.
have hFG y : f (g y)=y.
  by rewrite scalerDr scalerN !scalerA mulfV // !scale1r addrA subrr add0r.
split.
- split.
  + move=> j; exact: (@norm_class_open_restriction R X Y NX NY GX GY setT W (fun x => theta (f x)) j
      (fun _ _ => Logic.I) hW (hComp j)).
  have [_ [K [hK [hKU hOff]]]] := hT.
  exists ((fun y : E => g y) @` K); split.
  + exact: (@euclidean_affine_hom_compact_image R m m
      (r^-1 *: hom_of_linear (linear_id X)) (- (r^-1 *: b)) K hK).
  split.
  + move=> x [y hy <-]; by apply: (hPass _).2; rewrite hFG; exact: hKU.
  move=> x hx; apply: hOff=> hf.
  apply: hx; by exists (f x); last rewrite hGF.
move=> x hx.
have hDiff := @current_map_differential_actual R m k setT theta hAll (f x) Logic.I.
have eD : hom_comp (D setT theta (f x)) (r*:hom_of_linear (linear_id X)) = r*:D setT theta (f x).
  apply: hom_ext=> v; by rewrite hom_compE !hom_scaleE /= linearZ.
have hAf := @norm_affine_dilation_differential R X NX GX r b x.
rewrite ef in hAf.
have hChain := @norm_differential_chain R X X Y NX NX NY GX GX GY setT setT
  (fun z => f z) theta x _ _ hAf hDiff.
rewrite eD in hChain.
rewrite -(hSmooth (f x) ((hPass x).1 hx)).
apply: current_map_differential_unique.
exact: (@norm_differential_restrict R X Y NX NY (fun _ => True /\ True) W
  (fun y => theta (f y)) x _ (fun _ _ => conj I I) (@hW x hx) hChain).
Qed.
End InteriorAffineSystemTest.
