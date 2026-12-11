(** Federer (1969), 4.1.30, p. 388:
    the original full-fibre image density
    is defined and zero outside G(W).
    Every point of such a full
    fibre lies outside W and has
    its actual defined zero coefficient. No
    countability or nonempty-fibre premise is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  PartialFunctionUP PartialFunctionPostcomposition PartialFibreNumericalSum
  NumericalSum NonnegativeSum NonnegativeSumSupport
  CurrentAreaFibreSumUP CurrentRectifiableNormalisedImageUP
  CurrentRectifiableNormalisedImageSealed CurrentRectifiableImageDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_image_density_outside]: the
    full-fibre formula of 4.1.30, p. 388,
    vanishes outside the image of the
    original nonzero carrier. The exact graph
    includes empty and uncountable zero fibres,
    with no extension of an undefined
    summand inside W. *)
Theorem current_rectifiable_image_density_outside
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) y:
  ~(G @` W) y->
  partial_function_graph (@current_rectifiable_image_density R h2 n nu m W G xi) y 0.
Proof.
move=>hOutside;apply:(@current_rectifiable_image_density_graph
  R h2 n nu m W G xi y 0).2=>a.
apply:(@partial_fibre_numerical_sum_graph R (R_n R n) (R_n R nu) G
  (@current_area_fibre_pairing_integrand R (R_n R n) nu m
    (@CurrentRectifiableNormalisedImage.value R n nu m W G xi) a)
  y (pairing 0 a)%:E).2.
exists (fun _=>0%E);split.
- move=>x hPoint;exists 0;split.
  + apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W G xi x 0).2.
    left;split;last reflexivity.
    move=>hWX;apply:hOutside;exists x;first exact:hWX;exact:hPoint.
  + by rewrite -pairing_leftE linear0.
- rewrite -pairing_leftE linear0 numerical_sum_nonnegative;
    last by move=>x _;exact:lexx.
  by rewrite (nonnegative_sum_zero (fun x (_:G x=y)=>erefl (0%E : \bar R))).
Qed.
