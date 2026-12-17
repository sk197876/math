(** Federer (1969), 4.3.11, p. 449: the coordinates for a submersion
    put the original map in projection form. Take the full-target-rank
    case of the source chart in 3.1.18, pp. 229–230, so the target
    coordinates are the original coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerNorm HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity
  NormOpenDomainLaws NormDiffeomorphismUP FiniteLocalDiffeomorphism
  NormFiniteLinearBound EuclideanEpimorphismBlockChart EuclideanBlockLinearMaps
  NormSourceChart EuclideanProductBox NormDiffeomorphismRestriction LinearGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmersionChart.
Variable R : realType.
Variables n k : nat.
Local Notation m := (n+k)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation i := (@euclidean_first_injection_map R n k).

(** Source for [slice_transverse_submersion_chart]: 3.1.18, pp. 229–230,
    with rank equal to the full target dimension, as used in the
    last paragraph of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_submersion_chart (A : set X) (F : X->Y) (D : X->Hom X Y) a :
  A a -> is_norm_class_one_field NX NY A F D -> (forall y, exists x, D a x=y) ->
  exists (g G : X->X) (U : set X) (e : R), 0<e /\ U a /\ U `<=` A /\
    is_norm_diffeomorphism hNX hNX U (@euclidean_product_box R n k (g a) e) g G 1 /\
    forall x, p (g x)=F x.
Proof.
move=> ha hD hOnto.
have [b [c [hbc [hcb hp]]]] := @euclidean_epimorphism_block_chart_exists R n k
  (hom_as_linear (D a)) hOnto.
pose idY := @hom_identity R Y.
have hb := @norm_finite_linear_bounded R X X NX NX hNX hNX m
  (@coordinate_basis R m) (@coordinate_basisP R m) b.
have hi := @norm_finite_linear_bounded R Y X NY NX hNY hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) i.
have hId := @norm_finite_linear_bounded R Y Y NY NY hNY hNY n
  (@coordinate_basis R n) (@coordinate_basisP R n) idY.
have hLin := @norm_finite_linear_bounded R X Y NX NY hNX hNY m
  (@coordinate_basis R m) (@coordinate_basisP R m) (D a).
pose g := @norm_source_chart R X Y Y b i idY (D a) F.
have hF := (@norm_class_firstP R X Y NX NY hNX hNY A F).2 (ex_intro _ D hD).
have hg := @norm_source_chart_class R X Y Y NX NY NY hNX hNY hNY A b i idY
  (D a) F 1%N hb hi hId hLin hF.
have hga := @norm_source_chart_differential R X Y Y NX NY NY hNX hNY hNY A b i idY
  (D a) F a hb hi hId (norm_class_one_differential hD ha).
have [Dg hDg] := (@norm_class_firstP R X X NX NX hNX hNX A g).1 hg.
have eD := norm_differential_unique hNX hNX (norm_class_one_differential hDg ha) hga.
have hinj : injective (Dg a) by rewrite eD; exact: can_inj hbc.
have [r [hr [hSub [G hChart]]]] := @finite_local_diffeomorphism R X
  (@euclidean_inner_product R m) (@euclidean_inner_productP R m) hNX m
  (@coordinate_basis R m) (@coordinate_basisP R m) A g Dg a 1%N hg hDg ha hinj.
pose O := [set x | NX (x-a)<r].
pose T := g @` O.
have haO : O a.
  change (is_true (NX (a-a)<r)); by rewrite subrr inner_norm0.
have hgaT : T (g a) by exists a.
have hInv := @norm_diffeomorphism_inverse_class R X X NX NX hNX hNX O T g G 1%N hChart.
have hT := (@norm_class_continuous R X X NX NX hNX hNX T G 1%N hInv (g a) hgaT).1.
have [e [he hFit]] := @euclidean_product_box_fits R n k T (g a) hT.
pose B := @euclidean_product_box R n k (g a) e.
pose U := [set x | O x /\ B (g x)].
have hNew := @norm_diffeomorphism_target_restriction R X X NX NX hNX hNX O T B g G 1%N
  hChart hFit (fun y hy=>@euclidean_product_box_open R n k (g a) e y hy).
exists g,G,U,e; split=> //; split; first by split=> //; exact: euclidean_product_box_center he.
split; first by move=> x hx; exact: hSub x hx.1.
split; first exact: hNew.
move=> x; exact: (@norm_source_chart_prefix R X Y Y b i idY (D a) p F
  (@euclidean_first_block_injectionK R n k) hp x).
Qed.
End SubmersionChart.
