(set-option :auto_config false)
(set-option :smt.mbqi false)
(set-option :smt.case_split 3)
(set-option :smt.qi.eager_threshold 100.0)
(set-option :smt.delay_units true)
(set-option :smt.arith.solver 2)
(set-option :smt.arith.nl false)
(set-option :pi.enabled false)
(set-option :rewriter.sort_disjunctions false)

;; Prelude

;; AIR prelude
(declare-sort %%Function%% 0)

(declare-sort FuelId 0)
(declare-sort Fuel 0)
(declare-const zero Fuel)
(declare-fun succ (Fuel) Fuel)
(declare-fun fuel_bool (FuelId) Bool)
(declare-fun fuel_bool_default (FuelId) Bool)
(declare-const fuel_defaults Bool)
(assert
 (=>
  fuel_defaults
  (forall ((id FuelId)) (!
    (= (fuel_bool id) (fuel_bool_default id))
    :pattern ((fuel_bool id))
    :qid prelude_fuel_defaults
    :skolemid skolem_prelude_fuel_defaults
))))
(declare-datatypes ((fndef 0)) (((fndef_singleton))))
(declare-sort Poly 0)
(declare-sort Height 0)
(declare-fun I (Int) Poly)
(declare-fun B (Bool) Poly)
(declare-fun R (Real) Poly)
(declare-fun F (fndef) Poly)
(declare-fun %I (Poly) Int)
(declare-fun %B (Poly) Bool)
(declare-fun %R (Poly) Real)
(declare-fun %F (Poly) fndef)
(declare-sort Type 0)
(declare-const BOOL Type)
(declare-const INT Type)
(declare-const NAT Type)
(declare-const REAL Type)
(declare-const CHAR Type)
(declare-const USIZE Type)
(declare-const ISIZE Type)
(declare-const TYPE%t%tuple%0. Type)
(declare-fun UINT (Int) Type)
(declare-fun SINT (Int) Type)
(declare-fun FLOAT (Int) Type)
(declare-fun CONST_INT (Int) Type)
(declare-fun CONST_BOOL (Bool) Type)
(declare-sort Dcr 0)
(declare-const $ Dcr)
(declare-const $slice Dcr)
(declare-const $dyn Dcr)
(declare-fun DST (Dcr) Dcr)
(declare-fun REF (Dcr) Dcr)
(declare-fun BOX (Dcr Type Dcr) Dcr)
(declare-fun RC (Dcr Type Dcr) Dcr)
(declare-fun ARC (Dcr Type Dcr) Dcr)
(declare-fun GHOST (Dcr) Dcr)
(declare-fun TRACKED (Dcr) Dcr)
(declare-fun NEVER (Dcr) Dcr)
(declare-fun CONST_PTR (Dcr) Dcr)
(declare-fun ARRAY (Dcr Type Dcr Type) Type)
(declare-fun MUTREF (Dcr Type) Type)
(declare-fun SLICE (Dcr Type) Type)
(declare-const STRSLICE Type)
(declare-const ALLOCATOR_GLOBAL Type)
(declare-fun PTR (Dcr Type) Type)
(declare-fun has_type (Poly Type) Bool)
(declare-fun sized (Dcr) Bool)
(declare-fun as_type (Poly Type) Poly)
(declare-fun mk_fun (Type %%Function%%) %%Function%%)
(declare-fun const_int (Type) Int)
(declare-fun const_bool (Type) Bool)
(declare-fun mut_ref_current% (Poly) Poly)
(declare-fun mut_ref_future% (Poly) Poly)
(declare-fun mut_ref_update_current% (Poly Poly) Poly)
(assert
 (forall ((m Poly) (arg Poly)) (!
   (= (mut_ref_current% (mut_ref_update_current% m arg)) arg)
   :pattern ((mut_ref_update_current% m arg))
   :qid prelude_mut_ref_update_current_current
   :skolemid skolem_prelude_mut_ref_update_current_current
)))
(assert
 (forall ((m Poly) (arg Poly)) (!
   (= (mut_ref_future% (mut_ref_update_current% m arg)) (mut_ref_future% m))
   :pattern ((mut_ref_update_current% m arg))
   :qid prelude_mut_ref_update_current_future
   :skolemid skolem_prelude_mut_ref_update_current_future
)))
(assert
 (forall ((m Poly) (d Dcr) (t Type)) (!
   (=>
    (has_type m (MUTREF d t))
    (has_type (mut_ref_current% m) t)
   )
   :pattern ((has_type m (MUTREF d t)) (mut_ref_current% m))
   :qid prelude_mut_ref_current_has_type
   :skolemid skolem_prelude_mut_ref_current_has_type
)))
(assert
 (forall ((m Poly) (d Dcr) (t Type)) (!
   (=>
    (has_type m (MUTREF d t))
    (has_type (mut_ref_future% m) t)
   )
   :pattern ((has_type m (MUTREF d t)) (mut_ref_future% m))
   :qid prelude_mut_ref_future_has_type
   :skolemid skolem_prelude_mut_ref_future_has_type
)))
(assert
 (forall ((m Poly) (d Dcr) (t Type) (arg Poly)) (!
   (=>
    (and
     (has_type m (MUTREF d t))
     (has_type arg t)
    )
    (has_type (mut_ref_update_current% m arg) (MUTREF d t))
   )
   :pattern ((has_type m (MUTREF d t)) (mut_ref_update_current% m arg))
   :qid prelude_mut_ref_update_has_type
   :skolemid skolem_prelude_mut_ref_update_has_type
)))
(assert
 (forall ((d Dcr)) (!
   (=>
    (sized d)
    (sized (DST d))
   )
   :pattern ((sized (DST d)))
   :qid prelude_sized_decorate_struct_inherit
   :skolemid skolem_prelude_sized_decorate_struct_inherit
)))
(assert
 (forall ((d Dcr)) (!
   (sized (REF d))
   :pattern ((sized (REF d)))
   :qid prelude_sized_decorate_ref
   :skolemid skolem_prelude_sized_decorate_ref
)))
(assert
 (forall ((d Dcr) (t Type) (d2 Dcr)) (!
   (sized (BOX d t d2))
   :pattern ((sized (BOX d t d2)))
   :qid prelude_sized_decorate_box
   :skolemid skolem_prelude_sized_decorate_box
)))
(assert
 (forall ((d Dcr) (t Type) (d2 Dcr)) (!
   (sized (RC d t d2))
   :pattern ((sized (RC d t d2)))
   :qid prelude_sized_decorate_rc
   :skolemid skolem_prelude_sized_decorate_rc
)))
(assert
 (forall ((d Dcr) (t Type) (d2 Dcr)) (!
   (sized (ARC d t d2))
   :pattern ((sized (ARC d t d2)))
   :qid prelude_sized_decorate_arc
   :skolemid skolem_prelude_sized_decorate_arc
)))
(assert
 (forall ((d Dcr)) (!
   (sized (GHOST d))
   :pattern ((sized (GHOST d)))
   :qid prelude_sized_decorate_ghost
   :skolemid skolem_prelude_sized_decorate_ghost
)))
(assert
 (forall ((d Dcr)) (!
   (sized (TRACKED d))
   :pattern ((sized (TRACKED d)))
   :qid prelude_sized_decorate_tracked
   :skolemid skolem_prelude_sized_decorate_tracked
)))
(assert
 (forall ((d Dcr)) (!
   (sized (NEVER d))
   :pattern ((sized (NEVER d)))
   :qid prelude_sized_decorate_never
   :skolemid skolem_prelude_sized_decorate_never
)))
(assert
 (forall ((d Dcr)) (!
   (sized (CONST_PTR d))
   :pattern ((sized (CONST_PTR d)))
   :qid prelude_sized_decorate_const_ptr
   :skolemid skolem_prelude_sized_decorate_const_ptr
)))
(assert
 (sized $)
)
(assert
 (forall ((i Int)) (!
   (= i (const_int (CONST_INT i)))
   :pattern ((CONST_INT i))
   :qid prelude_type_id_const_int
   :skolemid skolem_prelude_type_id_const_int
)))
(assert
 (forall ((b Bool)) (!
   (= b (const_bool (CONST_BOOL b)))
   :pattern ((CONST_BOOL b))
   :qid prelude_type_id_const_bool
   :skolemid skolem_prelude_type_id_const_bool
)))
(assert
 (forall ((b Bool)) (!
   (has_type (B b) BOOL)
   :pattern ((has_type (B b) BOOL))
   :qid prelude_has_type_bool
   :skolemid skolem_prelude_has_type_bool
)))
(assert
 (forall ((r Real)) (!
   (has_type (R r) REAL)
   :pattern ((has_type (R r) REAL))
   :qid prelude_has_type_real
   :skolemid skolem_prelude_has_type_real
)))
(assert
 (forall ((x Poly) (t Type)) (!
   (and
    (has_type (as_type x t) t)
    (=>
     (has_type x t)
     (= x (as_type x t))
   ))
   :pattern ((as_type x t))
   :qid prelude_as_type
   :skolemid skolem_prelude_as_type
)))
(assert
 (forall ((x Bool)) (!
   (= x (%B (B x)))
   :pattern ((B x))
   :qid prelude_unbox_box_bool
   :skolemid skolem_prelude_unbox_box_bool
)))
(assert
 (forall ((x Int)) (!
   (= x (%I (I x)))
   :pattern ((I x))
   :qid prelude_unbox_box_int
   :skolemid skolem_prelude_unbox_box_int
)))
(assert
 (forall ((x Real)) (!
   (= x (%R (R x)))
   :pattern ((R x))
   :qid prelude_unbox_box_real
   :skolemid skolem_prelude_unbox_box_real
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x BOOL)
    (= x (B (%B x)))
   )
   :pattern ((has_type x BOOL))
   :qid prelude_box_unbox_bool
   :skolemid skolem_prelude_box_unbox_bool
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x INT)
    (= x (I (%I x)))
   )
   :pattern ((has_type x INT))
   :qid prelude_box_unbox_int
   :skolemid skolem_prelude_box_unbox_int
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x NAT)
    (= x (I (%I x)))
   )
   :pattern ((has_type x NAT))
   :qid prelude_box_unbox_nat
   :skolemid skolem_prelude_box_unbox_nat
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x USIZE)
    (= x (I (%I x)))
   )
   :pattern ((has_type x USIZE))
   :qid prelude_box_unbox_usize
   :skolemid skolem_prelude_box_unbox_usize
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x ISIZE)
    (= x (I (%I x)))
   )
   :pattern ((has_type x ISIZE))
   :qid prelude_box_unbox_isize
   :skolemid skolem_prelude_box_unbox_isize
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (UINT bits))
    (= x (I (%I x)))
   )
   :pattern ((has_type x (UINT bits)))
   :qid prelude_box_unbox_uint
   :skolemid skolem_prelude_box_unbox_uint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (SINT bits))
    (= x (I (%I x)))
   )
   :pattern ((has_type x (SINT bits)))
   :qid prelude_box_unbox_sint
   :skolemid skolem_prelude_box_unbox_sint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (FLOAT bits))
    (= x (I (%I x)))
   )
   :pattern ((has_type x (FLOAT bits)))
   :qid prelude_box_unbox_float
   :skolemid skolem_prelude_box_unbox_float
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x CHAR)
    (= x (I (%I x)))
   )
   :pattern ((has_type x CHAR))
   :qid prelude_box_unbox_char
   :skolemid skolem_prelude_box_unbox_char
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x REAL)
    (= x (R (%R x)))
   )
   :pattern ((has_type x REAL))
   :qid prelude_box_unbox_real
   :skolemid skolem_prelude_box_unbox_real
)))
(declare-fun ext_eq (Bool Type Poly Poly) Bool)
(assert
 (forall ((deep Bool) (t Type) (x Poly) (y Poly)) (!
   (= (= x y) (ext_eq deep t x y))
   :pattern ((ext_eq deep t x y))
   :qid prelude_ext_eq
   :skolemid skolem_prelude_ext_eq
)))
(declare-const SZ Int)
(assert
 (or
  (= SZ 32)
  (= SZ 64)
))
(declare-fun uHi (Int) Int)
(declare-fun iLo (Int) Int)
(declare-fun iHi (Int) Int)
(assert
 (= (uHi 8) 256)
)
(assert
 (= (uHi 16) 65536)
)
(assert
 (= (uHi 32) 4294967296)
)
(assert
 (= (uHi 64) 18446744073709551616)
)
(assert
 (= (uHi 128) (+ 1 340282366920938463463374607431768211455))
)
(assert
 (= (iLo 8) (- 128))
)
(assert
 (= (iLo 16) (- 32768))
)
(assert
 (= (iLo 32) (- 2147483648))
)
(assert
 (= (iLo 64) (- 9223372036854775808))
)
(assert
 (= (iLo 128) (- 170141183460469231731687303715884105728))
)
(assert
 (= (iHi 8) 128)
)
(assert
 (= (iHi 16) 32768)
)
(assert
 (= (iHi 32) 2147483648)
)
(assert
 (= (iHi 64) 9223372036854775808)
)
(assert
 (= (iHi 128) 170141183460469231731687303715884105728)
)
(declare-fun nClip (Int) Int)
(declare-fun uClip (Int Int) Int)
(declare-fun iClip (Int Int) Int)
(declare-fun charClip (Int) Int)
(assert
 (forall ((i Int)) (!
   (and
    (<= 0 (nClip i))
    (=>
     (<= 0 i)
     (= i (nClip i))
   ))
   :pattern ((nClip i))
   :qid prelude_nat_clip
   :skolemid skolem_prelude_nat_clip
)))
(assert
 (forall ((bits Int) (i Int)) (!
   (and
    (<= 0 (uClip bits i))
    (< (uClip bits i) (uHi bits))
    (=>
     (and
      (<= 0 i)
      (< i (uHi bits))
     )
     (= i (uClip bits i))
   ))
   :pattern ((uClip bits i))
   :qid prelude_u_clip
   :skolemid skolem_prelude_u_clip
)))
(assert
 (forall ((bits Int) (i Int)) (!
   (and
    (<= (iLo bits) (iClip bits i))
    (< (iClip bits i) (iHi bits))
    (=>
     (and
      (<= (iLo bits) i)
      (< i (iHi bits))
     )
     (= i (iClip bits i))
   ))
   :pattern ((iClip bits i))
   :qid prelude_i_clip
   :skolemid skolem_prelude_i_clip
)))
(assert
 (forall ((i Int)) (!
   (and
    (or
     (and
      (<= 0 (charClip i))
      (<= (charClip i) 55295)
     )
     (and
      (<= 57344 (charClip i))
      (<= (charClip i) 1114111)
    ))
    (=>
     (or
      (and
       (<= 0 i)
       (<= i 55295)
      )
      (and
       (<= 57344 i)
       (<= i 1114111)
     ))
     (= i (charClip i))
   ))
   :pattern ((charClip i))
   :qid prelude_char_clip
   :skolemid skolem_prelude_char_clip
)))
(declare-fun uInv (Int Int) Bool)
(declare-fun iInv (Int Int) Bool)
(declare-fun charInv (Int) Bool)
(assert
 (forall ((bits Int) (i Int)) (!
   (= (uInv bits i) (and
     (<= 0 i)
     (< i (uHi bits))
   ))
   :pattern ((uInv bits i))
   :qid prelude_u_inv
   :skolemid skolem_prelude_u_inv
)))
(assert
 (forall ((bits Int) (i Int)) (!
   (= (iInv bits i) (and
     (<= (iLo bits) i)
     (< i (iHi bits))
   ))
   :pattern ((iInv bits i))
   :qid prelude_i_inv
   :skolemid skolem_prelude_i_inv
)))
(assert
 (forall ((i Int)) (!
   (= (charInv i) (or
     (and
      (<= 0 i)
      (<= i 55295)
     )
     (and
      (<= 57344 i)
      (<= i 1114111)
   )))
   :pattern ((charInv i))
   :qid prelude_char_inv
   :skolemid skolem_prelude_char_inv
)))
(assert
 (forall ((x Int)) (!
   (has_type (I x) INT)
   :pattern ((has_type (I x) INT))
   :qid prelude_has_type_int
   :skolemid skolem_prelude_has_type_int
)))
(assert
 (forall ((x Int)) (!
   (=>
    (<= 0 x)
    (has_type (I x) NAT)
   )
   :pattern ((has_type (I x) NAT))
   :qid prelude_has_type_nat
   :skolemid skolem_prelude_has_type_nat
)))
(assert
 (forall ((x Int)) (!
   (=>
    (uInv SZ x)
    (has_type (I x) USIZE)
   )
   :pattern ((has_type (I x) USIZE))
   :qid prelude_has_type_usize
   :skolemid skolem_prelude_has_type_usize
)))
(assert
 (forall ((x Int)) (!
   (=>
    (iInv SZ x)
    (has_type (I x) ISIZE)
   )
   :pattern ((has_type (I x) ISIZE))
   :qid prelude_has_type_isize
   :skolemid skolem_prelude_has_type_isize
)))
(assert
 (forall ((bits Int) (x Int)) (!
   (=>
    (uInv bits x)
    (has_type (I x) (UINT bits))
   )
   :pattern ((has_type (I x) (UINT bits)))
   :qid prelude_has_type_uint
   :skolemid skolem_prelude_has_type_uint
)))
(assert
 (forall ((bits Int) (x Int)) (!
   (=>
    (iInv bits x)
    (has_type (I x) (SINT bits))
   )
   :pattern ((has_type (I x) (SINT bits)))
   :qid prelude_has_type_sint
   :skolemid skolem_prelude_has_type_sint
)))
(assert
 (forall ((bits Int) (x Int)) (!
   (=>
    (uInv bits x)
    (has_type (I x) (FLOAT bits))
   )
   :pattern ((has_type (I x) (FLOAT bits)))
   :qid prelude_has_type_float
   :skolemid skolem_prelude_has_type_float
)))
(assert
 (forall ((x Int)) (!
   (=>
    (charInv x)
    (has_type (I x) CHAR)
   )
   :pattern ((has_type (I x) CHAR))
   :qid prelude_has_type_char
   :skolemid skolem_prelude_has_type_char
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x NAT)
    (<= 0 (%I x))
   )
   :pattern ((has_type x NAT))
   :qid prelude_unbox_int
   :skolemid skolem_prelude_unbox_int
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x USIZE)
    (uInv SZ (%I x))
   )
   :pattern ((has_type x USIZE))
   :qid prelude_unbox_usize
   :skolemid skolem_prelude_unbox_usize
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x CHAR)
    (charInv (%I x))
   )
   :pattern ((has_type x CHAR))
   :qid prelude_unbox_char
   :skolemid skolem_prelude_unbox_char
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x ISIZE)
    (iInv SZ (%I x))
   )
   :pattern ((has_type x ISIZE))
   :qid prelude_unbox_isize
   :skolemid skolem_prelude_unbox_isize
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (UINT bits))
    (uInv bits (%I x))
   )
   :pattern ((has_type x (UINT bits)))
   :qid prelude_unbox_uint
   :skolemid skolem_prelude_unbox_uint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (SINT bits))
    (iInv bits (%I x))
   )
   :pattern ((has_type x (SINT bits)))
   :qid prelude_unbox_sint
   :skolemid skolem_prelude_unbox_sint
)))
(assert
 (forall ((bits Int) (x Poly)) (!
   (=>
    (has_type x (FLOAT bits))
    (uInv bits (%I x))
   )
   :pattern ((has_type x (FLOAT bits)))
   :qid prelude_unbox_float
   :skolemid skolem_prelude_unbox_float
)))
(declare-fun Add (Int Int) Int)
(declare-fun Sub (Int Int) Int)
(declare-fun Mul (Int Int) Int)
(declare-fun EucDiv (Int Int) Int)
(declare-fun EucMod (Int Int) Int)
(declare-fun RAdd (Real Real) Real)
(declare-fun RSub (Real Real) Real)
(declare-fun RMul (Real Real) Real)
(declare-fun RDiv (Real Real) Real)
(assert
 (forall ((x Int) (y Int)) (!
   (= (Add x y) (+ x y))
   :pattern ((Add x y))
   :qid prelude_add
   :skolemid skolem_prelude_add
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (Sub x y) (- x y))
   :pattern ((Sub x y))
   :qid prelude_sub
   :skolemid skolem_prelude_sub
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (Mul x y) (* x y))
   :pattern ((Mul x y))
   :qid prelude_mul
   :skolemid skolem_prelude_mul
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (EucDiv x y) (div x y))
   :pattern ((EucDiv x y))
   :qid prelude_eucdiv
   :skolemid skolem_prelude_eucdiv
)))
(assert
 (forall ((x Int) (y Int)) (!
   (= (EucMod x y) (mod x y))
   :pattern ((EucMod x y))
   :qid prelude_eucmod
   :skolemid skolem_prelude_eucmod
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RAdd x y) (+ x y))
   :pattern ((RAdd x y))
   :qid prelude_radd
   :skolemid skolem_prelude_radd
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RSub x y) (- x y))
   :pattern ((RSub x y))
   :qid prelude_rsub
   :skolemid skolem_prelude_rsub
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RMul x y) (* x y))
   :pattern ((RMul x y))
   :qid prelude_rmul
   :skolemid skolem_prelude_rmul
)))
(assert
 (forall ((x Real) (y Real)) (!
   (= (RDiv x y) (/ x y))
   :pattern ((RDiv x y))
   :qid prelude_rdiv
   :skolemid skolem_prelude_rdiv
)))
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (and
     (<= 0 x)
     (<= 0 y)
    )
    (<= 0 (Mul x y))
   )
   :pattern ((Mul x y))
   :qid prelude_mul_nats
   :skolemid skolem_prelude_mul_nats
)))
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (and
     (<= 0 x)
     (< 0 y)
    )
    (and
     (<= 0 (EucDiv x y))
     (<= (EucDiv x y) x)
   ))
   :pattern ((EucDiv x y))
   :qid prelude_div_unsigned_in_bounds
   :skolemid skolem_prelude_div_unsigned_in_bounds
)))
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (and
     (<= 0 x)
     (< 0 y)
    )
    (and
     (<= 0 (EucMod x y))
     (< (EucMod x y) y)
   ))
   :pattern ((EucMod x y))
   :qid prelude_mod_unsigned_in_bounds
   :skolemid skolem_prelude_mod_unsigned_in_bounds
)))
(declare-fun bitxor (Poly Poly) Int)
(declare-fun bitand (Poly Poly) Int)
(declare-fun bitor (Poly Poly) Int)
(declare-fun bitshr (Poly Poly) Int)
(declare-fun bitshl (Poly Poly) Int)
(declare-fun bitnot (Poly) Int)
(assert
 (forall ((x Poly)) (!
   (= (bitnot x) (- (- 0 (%I x)) 1))
   :pattern ((bitnot x))
   :qid prelude_bit_not
   :skolemid skolem_prelude_bit_not
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (uInv bits (%I y))
    )
    (uInv bits (bitxor x y))
   )
   :pattern ((uClip bits (bitxor x y)))
   :qid prelude_bit_xor_u_inv
   :skolemid skolem_prelude_bit_xor_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (iInv bits (%I y))
    )
    (iInv bits (bitxor x y))
   )
   :pattern ((iClip bits (bitxor x y)))
   :qid prelude_bit_xor_i_inv
   :skolemid skolem_prelude_bit_xor_i_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (uInv bits (%I y))
    )
    (uInv bits (bitor x y))
   )
   :pattern ((uClip bits (bitor x y)))
   :qid prelude_bit_or_u_inv
   :skolemid skolem_prelude_bit_or_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (iInv bits (%I y))
    )
    (iInv bits (bitor x y))
   )
   :pattern ((iClip bits (bitor x y)))
   :qid prelude_bit_or_i_inv
   :skolemid skolem_prelude_bit_or_i_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (uInv bits (%I y))
    )
    (uInv bits (bitand x y))
   )
   :pattern ((uClip bits (bitand x y)))
   :qid prelude_bit_and_u_inv
   :skolemid skolem_prelude_bit_and_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (iInv bits (%I y))
    )
    (iInv bits (bitand x y))
   )
   :pattern ((iClip bits (bitand x y)))
   :qid prelude_bit_and_i_inv
   :skolemid skolem_prelude_bit_and_i_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (uInv bits (%I x))
     (<= 0 (%I y))
    )
    (uInv bits (bitshr x y))
   )
   :pattern ((uClip bits (bitshr x y)))
   :qid prelude_bit_shr_u_inv
   :skolemid skolem_prelude_bit_shr_u_inv
)))
(assert
 (forall ((x Poly) (y Poly) (bits Int)) (!
   (=>
    (and
     (iInv bits (%I x))
     (<= 0 (%I y))
    )
    (iInv bits (bitshr x y))
   )
   :pattern ((iClip bits (bitshr x y)))
   :qid prelude_bit_shr_i_inv
   :skolemid skolem_prelude_bit_shr_i_inv
)))
(declare-fun singular_mod (Int Int) Int)
(assert
 (forall ((x Int) (y Int)) (!
   (=>
    (not (= y 0))
    (= (EucMod x y) (singular_mod x y))
   )
   :pattern ((singular_mod x y))
   :qid prelude_singularmod
   :skolemid skolem_prelude_singularmod
)))
(declare-fun has_resolved (Dcr Type Poly) Bool)
(declare-fun closure_req (Type Dcr Type Poly Poly) Bool)
(declare-fun closure_ens (Type Dcr Type Poly Poly Poly) Bool)
(declare-fun closure_opens_invariants (Type Dcr Type Dcr Type Poly Poly) Poly)
(declare-fun default_ens (Type Dcr Type Poly Poly Poly) Bool)
(declare-fun height (Poly) Height)
(declare-fun height_lt (Height Height) Bool)
(declare-fun fun_from_recursive_field (Poly) Poly)
(declare-fun check_decrease_height (Poly Poly Bool) Bool)
(assert
 (forall ((cur Poly) (prev Poly) (otherwise Bool)) (!
   (= (check_decrease_height cur prev otherwise) (or
     (height_lt (height cur) (height prev))
     (and
      (= (height cur) (height prev))
      otherwise
   )))
   :pattern ((check_decrease_height cur prev otherwise))
   :qid prelude_check_decrease_height
   :skolemid skolem_prelude_check_decrease_height
)))
(assert
 (forall ((cur Int) (prev Int)) (!
   (= (height_lt (height (I cur)) (height (I prev))) (and
     (<= 0 cur)
     (< cur prev)
   ))
   :pattern ((height_lt (height (I cur)) (height (I prev))))
   :qid prelude_check_decrease_int_height
   :skolemid skolem_prelude_check_decrease_int_height
)))
(assert
 (forall ((x Height) (y Height)) (!
   (= (height_lt x y) (and
     ((_ partial-order 0) x y)
     (not (= x y))
   ))
   :pattern ((height_lt x y))
   :qid prelude_height_lt
   :skolemid skolem_prelude_height_lt
)))

;; MODULE 'module sm'

;; Fuel
(declare-const fuel%vstd!t%function.axiom_fn_mut_call_requires. FuelId)
(declare-const fuel%vstd!t%function.axiom_fn_mut_call_ensures. FuelId)
(declare-const fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.initialize. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.increment. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.stutter. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.next_by. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.next. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.init_by. FuelId)
(declare-const fuel%counter!t%sm.t%CounterSM.impl&%4.init. FuelId)
(declare-const fuel%counter!t%plain.init. FuelId)
(declare-const fuel%counter!t%plain.incr. FuelId)
(declare-const fuel%counter!t%plain.stutter. FuelId)
(declare-const fuel%counter!t%plain.next. FuelId)
(declare-const fuel%vstd!t%array.group_array_axioms. FuelId)
(declare-const fuel%vstd!t%function.group_function_axioms. FuelId)
(declare-const fuel%vstd!t%imap.group_imap_lemmas. FuelId)
(declare-const fuel%vstd!t%iset.group_iset_lemmas. FuelId)
(declare-const fuel%vstd!t%laws_cmp.group_laws_cmp. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%bool_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u8_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i8_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u16_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i16_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u32_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i32_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u64_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i64_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%u128_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%i128_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%usize_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%isize_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_1_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_2_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_3_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_4_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_5_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_6_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_7_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_8_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_9_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_10_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_11_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%tuple_12_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%box_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%rc_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.t%arc_laws.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%laws_eq.group_laws_eq. FuelId)
(declare-const fuel%vstd!t%layout.group_align_properties. FuelId)
(declare-const fuel%vstd!t%layout.group_layout_axioms. FuelId)
(declare-const fuel%vstd!t%map.group_map_lemmas. FuelId)
(declare-const fuel%vstd!t%multiset.group_multiset_axioms. FuelId)
(declare-const fuel%vstd!t%mut_ref.group_mut_ref_axioms. FuelId)
(declare-const fuel%vstd!t%raw_ptr.group_raw_ptr_axioms. FuelId)
(declare-const fuel%vstd!t%seq.group_seq_lemmas. FuelId)
(declare-const fuel%vstd!t%seq_lib.group_filter_ensures. FuelId)
(declare-const fuel%vstd!t%seq_lib.group_seq_lib_default. FuelId)
(declare-const fuel%vstd!t%set.group_set_lemmas. FuelId)
(declare-const fuel%vstd!t%set_lib.group_set_lib_default. FuelId)
(declare-const fuel%vstd!t%slice.group_slice_axioms. FuelId)
(declare-const fuel%vstd!t%string.group_string_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%bits.group_bits_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%borrow.group_borrow_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%control_flow.group_control_flow_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%iter.group_iter_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%manually_drop.group_manually_drop_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%btree.group_btree_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%hash.group_hash_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%range.group_range_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%vec.group_vec_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%vecdeque.group_vec_dequeue_axioms. FuelId)
(declare-const fuel%vstd!t%std_specs.t%nonzero.group_nonzero_axioms. FuelId)
(declare-const fuel%vstd!group_vstd_default. FuelId)
(assert
 (distinct fuel%vstd!t%function.axiom_fn_mut_call_requires. fuel%vstd!t%function.axiom_fn_mut_call_ensures.
  fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants. fuel%counter!t%sm.t%CounterSM.impl&%4.initialize.
  fuel%counter!t%sm.t%CounterSM.impl&%4.increment. fuel%counter!t%sm.t%CounterSM.impl&%4.stutter.
  fuel%counter!t%sm.t%CounterSM.impl&%4.next_by. fuel%counter!t%sm.t%CounterSM.impl&%4.next.
  fuel%counter!t%sm.t%CounterSM.impl&%4.init_by. fuel%counter!t%sm.t%CounterSM.impl&%4.init.
  fuel%counter!t%plain.init. fuel%counter!t%plain.incr. fuel%counter!t%plain.stutter.
  fuel%counter!t%plain.next. fuel%vstd!t%array.group_array_axioms. fuel%vstd!t%function.group_function_axioms.
  fuel%vstd!t%imap.group_imap_lemmas. fuel%vstd!t%iset.group_iset_lemmas. fuel%vstd!t%laws_cmp.group_laws_cmp.
  fuel%vstd!t%laws_eq.t%bool_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u8_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i8_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u16_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i16_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u32_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i32_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u64_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i64_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%u128_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%i128_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%usize_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%isize_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_1_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_2_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_3_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_4_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_5_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_6_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_7_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_8_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_9_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_10_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%tuple_11_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%tuple_12_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%box_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.t%rc_laws.group_laws_eq. fuel%vstd!t%laws_eq.t%arc_laws.group_laws_eq.
  fuel%vstd!t%laws_eq.group_laws_eq. fuel%vstd!t%layout.group_align_properties. fuel%vstd!t%layout.group_layout_axioms.
  fuel%vstd!t%map.group_map_lemmas. fuel%vstd!t%multiset.group_multiset_axioms. fuel%vstd!t%mut_ref.group_mut_ref_axioms.
  fuel%vstd!t%raw_ptr.group_raw_ptr_axioms. fuel%vstd!t%seq.group_seq_lemmas. fuel%vstd!t%seq_lib.group_filter_ensures.
  fuel%vstd!t%seq_lib.group_seq_lib_default. fuel%vstd!t%set.group_set_lemmas. fuel%vstd!t%set_lib.group_set_lib_default.
  fuel%vstd!t%slice.group_slice_axioms. fuel%vstd!t%string.group_string_axioms. fuel%vstd!t%std_specs.t%bits.group_bits_axioms.
  fuel%vstd!t%std_specs.t%borrow.group_borrow_axioms. fuel%vstd!t%std_specs.t%control_flow.group_control_flow_axioms.
  fuel%vstd!t%std_specs.t%iter.group_iter_axioms. fuel%vstd!t%std_specs.t%manually_drop.group_manually_drop_axioms.
  fuel%vstd!t%std_specs.t%btree.group_btree_axioms. fuel%vstd!t%std_specs.t%hash.group_hash_axioms.
  fuel%vstd!t%std_specs.t%range.group_range_axioms. fuel%vstd!t%std_specs.t%vec.group_vec_axioms.
  fuel%vstd!t%std_specs.t%vecdeque.group_vec_dequeue_axioms. fuel%vstd!t%std_specs.t%nonzero.group_nonzero_axioms.
  fuel%vstd!group_vstd_default.
))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%function.group_function_axioms.)
  (and
   (fuel_bool_default fuel%vstd!t%function.axiom_fn_mut_call_requires.)
   (fuel_bool_default fuel%vstd!t%function.axiom_fn_mut_call_ensures.)
   (fuel_bool_default fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants.)
)))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%laws_eq.group_laws_eq.)
  (and
   (fuel_bool_default fuel%vstd!t%laws_eq.t%bool_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u8_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i8_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u16_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i16_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u32_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i32_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u64_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i64_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%u128_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%i128_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%usize_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%isize_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_1_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_2_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_3_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_4_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_5_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_6_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_7_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_8_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_9_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_10_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_11_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%tuple_12_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%box_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%rc_laws.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_eq.t%arc_laws.group_laws_eq.)
)))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%layout.group_layout_axioms.)
  (fuel_bool_default fuel%vstd!t%layout.group_align_properties.)
))
(assert
 (=>
  (fuel_bool_default fuel%vstd!t%seq_lib.group_seq_lib_default.)
  (fuel_bool_default fuel%vstd!t%seq_lib.group_filter_ensures.)
))
(assert
 (fuel_bool_default fuel%vstd!group_vstd_default.)
)
(assert
 (=>
  (fuel_bool_default fuel%vstd!group_vstd_default.)
  (and
   (fuel_bool_default fuel%vstd!t%seq.group_seq_lemmas.)
   (fuel_bool_default fuel%vstd!t%seq_lib.group_seq_lib_default.)
   (fuel_bool_default fuel%vstd!t%map.group_map_lemmas.)
   (fuel_bool_default fuel%vstd!t%set.group_set_lemmas.)
   (fuel_bool_default fuel%vstd!t%imap.group_imap_lemmas.)
   (fuel_bool_default fuel%vstd!t%iset.group_iset_lemmas.)
   (fuel_bool_default fuel%vstd!t%set_lib.group_set_lib_default.)
   (fuel_bool_default fuel%vstd!t%multiset.group_multiset_axioms.)
   (fuel_bool_default fuel%vstd!t%function.group_function_axioms.)
   (fuel_bool_default fuel%vstd!t%laws_eq.group_laws_eq.)
   (fuel_bool_default fuel%vstd!t%laws_cmp.group_laws_cmp.)
   (fuel_bool_default fuel%vstd!t%slice.group_slice_axioms.)
   (fuel_bool_default fuel%vstd!t%array.group_array_axioms.)
   (fuel_bool_default fuel%vstd!t%string.group_string_axioms.)
   (fuel_bool_default fuel%vstd!t%raw_ptr.group_raw_ptr_axioms.)
   (fuel_bool_default fuel%vstd!t%layout.group_layout_axioms.)
   (fuel_bool_default fuel%vstd!t%mut_ref.group_mut_ref_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%range.group_range_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%bits.group_bits_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%control_flow.group_control_flow_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%manually_drop.group_manually_drop_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%iter.group_iter_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%nonzero.group_nonzero_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%borrow.group_borrow_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%vec.group_vec_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%vecdeque.group_vec_dequeue_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%hash.group_hash_axioms.)
   (fuel_bool_default fuel%vstd!t%std_specs.t%btree.group_btree_axioms.)
)))

;; Trait-Decls
(declare-fun tr_bound%core!t%marker.t%Tuple. (Dcr Type) Bool)
(declare-fun tr_bound%core!t%ops.t%function.t%FnOnce. (Dcr Type Dcr Type) Bool)
(declare-fun tr_bound%core!t%ops.t%function.t%FnMut. (Dcr Type Dcr Type) Bool)
(declare-fun tr_bound%core!t%ops.t%function.t%Fn. (Dcr Type Dcr Type) Bool)
(declare-fun tr_bound%core!t%alloc.t%Allocator. (Dcr Type) Bool)

;; Associated-Type-Decls
(declare-fun proj%%core!t%ops.t%function.t%FnOnce./Output (Dcr Type Dcr Type) Dcr)
(declare-fun proj%core!t%ops.t%function.t%FnOnce./Output (Dcr Type Dcr Type) Type)

;; Datatypes
(declare-datatypes ((counter!t%sm.t%CounterSM.t%State. 0) (counter!t%sm.t%CounterSM.t%Step.
   0
  ) (counter!t%sm.t%CounterSM.t%Config. 0) (counter!t%plain.t%CState. 0) (t%tuple%0.
   0
  )
 ) (((counter!t%sm.t%CounterSM.t%State./State (counter!t%sm.t%CounterSM.t%State./State/?x
     Int
   ))
  ) ((counter!t%sm.t%CounterSM.t%Step./increment) (counter!t%sm.t%CounterSM.t%Step./stutter)
   (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/?0
     counter!t%sm.t%CounterSM.t%State.
   ))
  ) ((counter!t%sm.t%CounterSM.t%Config./initialize) (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params
    (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/?0 counter!t%sm.t%CounterSM.t%State.)
   )
  ) ((counter!t%plain.t%CState./CState (counter!t%plain.t%CState./CState/?x Int)))
  ((t%tuple%0./tuple%0))
))
(declare-fun counter!t%sm.t%CounterSM.t%State./State/x (counter!t%sm.t%CounterSM.t%State.)
 Int
)
(declare-fun counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/0 (counter!t%sm.t%CounterSM.t%Step.)
 counter!t%sm.t%CounterSM.t%State.
)
(declare-fun counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/0 (counter!t%sm.t%CounterSM.t%Config.)
 counter!t%sm.t%CounterSM.t%State.
)
(declare-fun counter!t%plain.t%CState./CState/x (counter!t%plain.t%CState.) Int)
(declare-const TYPE%counter!t%sm.t%CounterSM.t%State. Type)
(declare-const TYPE%counter!t%sm.t%CounterSM.t%Step. Type)
(declare-const TYPE%counter!t%sm.t%CounterSM.t%Config. Type)
(declare-const TYPE%counter!t%plain.t%CState. Type)
(declare-fun Poly%counter!t%sm.t%CounterSM.t%State. (counter!t%sm.t%CounterSM.t%State.)
 Poly
)
(declare-fun %Poly%counter!t%sm.t%CounterSM.t%State. (Poly) counter!t%sm.t%CounterSM.t%State.)
(declare-fun Poly%counter!t%sm.t%CounterSM.t%Step. (counter!t%sm.t%CounterSM.t%Step.)
 Poly
)
(declare-fun %Poly%counter!t%sm.t%CounterSM.t%Step. (Poly) counter!t%sm.t%CounterSM.t%Step.)
(declare-fun Poly%counter!t%sm.t%CounterSM.t%Config. (counter!t%sm.t%CounterSM.t%Config.)
 Poly
)
(declare-fun %Poly%counter!t%sm.t%CounterSM.t%Config. (Poly) counter!t%sm.t%CounterSM.t%Config.)
(declare-fun Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState.) Poly)
(declare-fun %Poly%counter!t%plain.t%CState. (Poly) counter!t%plain.t%CState.)
(declare-fun Poly%t%tuple%0. (t%tuple%0.) Poly)
(declare-fun %Poly%t%tuple%0. (Poly) t%tuple%0.)
(assert
 (forall ((x counter!t%sm.t%CounterSM.t%State.)) (!
   (= x (%Poly%counter!t%sm.t%CounterSM.t%State. (Poly%counter!t%sm.t%CounterSM.t%State.
      x
   )))
   :pattern ((Poly%counter!t%sm.t%CounterSM.t%State. x))
   :qid internal_counter__sm__CounterSM__State_box_axiom_definition
   :skolemid skolem_internal_counter__sm__CounterSM__State_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%sm.t%CounterSM.t%State.)
    (= x (Poly%counter!t%sm.t%CounterSM.t%State. (%Poly%counter!t%sm.t%CounterSM.t%State.
       x
   ))))
   :pattern ((has_type x TYPE%counter!t%sm.t%CounterSM.t%State.))
   :qid internal_counter__sm__CounterSM__State_unbox_axiom_definition
   :skolemid skolem_internal_counter__sm__CounterSM__State_unbox_axiom_definition
)))
(assert
 (forall ((_x! Int)) (!
   (=>
    (<= 0 _x!)
    (has_type (Poly%counter!t%sm.t%CounterSM.t%State. (counter!t%sm.t%CounterSM.t%State./State
       _x!
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%State.
   ))
   :pattern ((has_type (Poly%counter!t%sm.t%CounterSM.t%State. (counter!t%sm.t%CounterSM.t%State./State
       _x!
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%State.
   ))
   :qid internal_counter!t__sm.t__CounterSM.t__State./State_constructor_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__State./State_constructor_definition
)))
(assert
 (forall ((x counter!t%sm.t%CounterSM.t%State.)) (!
   (= (counter!t%sm.t%CounterSM.t%State./State/x x) (counter!t%sm.t%CounterSM.t%State./State/?x
     x
   ))
   :pattern ((counter!t%sm.t%CounterSM.t%State./State/x x))
   :qid internal_counter!t__sm.t__CounterSM.t__State./State/x_accessor_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__State./State/x_accessor_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%sm.t%CounterSM.t%State.)
    (<= 0 (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
       x
   ))))
   :pattern ((counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
      x
     )
    ) (has_type x TYPE%counter!t%sm.t%CounterSM.t%State.)
   )
   :qid internal_counter!t__sm.t__CounterSM.t__State./State/x_invariant_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__State./State/x_invariant_definition
)))
(assert
 (forall ((deep Bool) (x Poly) (y Poly)) (!
   (=>
    (and
     (has_type x TYPE%counter!t%sm.t%CounterSM.t%State.)
     (has_type y TYPE%counter!t%sm.t%CounterSM.t%State.)
     (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
        x
       )
      ) (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
        y
    ))))
    (ext_eq deep TYPE%counter!t%sm.t%CounterSM.t%State. x y)
   )
   :pattern ((ext_eq deep TYPE%counter!t%sm.t%CounterSM.t%State. x y))
   :qid internal_counter!t__sm.t__CounterSM.t__State./State_ext_equal_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__State./State_ext_equal_definition
)))
(assert
 (forall ((x counter!t%sm.t%CounterSM.t%Step.)) (!
   (= x (%Poly%counter!t%sm.t%CounterSM.t%Step. (Poly%counter!t%sm.t%CounterSM.t%Step.
      x
   )))
   :pattern ((Poly%counter!t%sm.t%CounterSM.t%Step. x))
   :qid internal_counter__sm__CounterSM__Step_box_axiom_definition
   :skolemid skolem_internal_counter__sm__CounterSM__Step_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%sm.t%CounterSM.t%Step.)
    (= x (Poly%counter!t%sm.t%CounterSM.t%Step. (%Poly%counter!t%sm.t%CounterSM.t%Step.
       x
   ))))
   :pattern ((has_type x TYPE%counter!t%sm.t%CounterSM.t%Step.))
   :qid internal_counter__sm__CounterSM__Step_unbox_axiom_definition
   :skolemid skolem_internal_counter__sm__CounterSM__Step_unbox_axiom_definition
)))
(assert
 (has_type (Poly%counter!t%sm.t%CounterSM.t%Step. counter!t%sm.t%CounterSM.t%Step./increment)
  TYPE%counter!t%sm.t%CounterSM.t%Step.
))
(assert
 (has_type (Poly%counter!t%sm.t%CounterSM.t%Step. counter!t%sm.t%CounterSM.t%Step./stutter)
  TYPE%counter!t%sm.t%CounterSM.t%Step.
))
(assert
 (forall ((_0! counter!t%sm.t%CounterSM.t%State.)) (!
   (=>
    (has_type (Poly%counter!t%sm.t%CounterSM.t%State. _0!) TYPE%counter!t%sm.t%CounterSM.t%State.)
    (has_type (Poly%counter!t%sm.t%CounterSM.t%Step. (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params
       _0!
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%Step.
   ))
   :pattern ((has_type (Poly%counter!t%sm.t%CounterSM.t%Step. (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params
       _0!
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%Step.
   ))
   :qid internal_counter!t__sm.t__CounterSM.t__Step./dummy_to_use_type_params_constructor_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__Step./dummy_to_use_type_params_constructor_definition
)))
(assert
 (forall ((x counter!t%sm.t%CounterSM.t%Step.)) (!
   (= (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/0 x) (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/?0
     x
   ))
   :pattern ((counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/0 x))
   :qid internal_counter!t__sm.t__CounterSM.t__Step./dummy_to_use_type_params/0_accessor_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__Step./dummy_to_use_type_params/0_accessor_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%sm.t%CounterSM.t%Step.)
    (has_type (Poly%counter!t%sm.t%CounterSM.t%State. (counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/0
       (%Poly%counter!t%sm.t%CounterSM.t%Step. x)
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%State.
   ))
   :pattern ((counter!t%sm.t%CounterSM.t%Step./dummy_to_use_type_params/0 (%Poly%counter!t%sm.t%CounterSM.t%Step.
      x
     )
    ) (has_type x TYPE%counter!t%sm.t%CounterSM.t%Step.)
   )
   :qid internal_counter!t__sm.t__CounterSM.t__Step./dummy_to_use_type_params/0_invariant_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__Step./dummy_to_use_type_params/0_invariant_definition
)))
(assert
 (forall ((x counter!t%sm.t%CounterSM.t%Config.)) (!
   (= x (%Poly%counter!t%sm.t%CounterSM.t%Config. (Poly%counter!t%sm.t%CounterSM.t%Config.
      x
   )))
   :pattern ((Poly%counter!t%sm.t%CounterSM.t%Config. x))
   :qid internal_counter__sm__CounterSM__Config_box_axiom_definition
   :skolemid skolem_internal_counter__sm__CounterSM__Config_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%sm.t%CounterSM.t%Config.)
    (= x (Poly%counter!t%sm.t%CounterSM.t%Config. (%Poly%counter!t%sm.t%CounterSM.t%Config.
       x
   ))))
   :pattern ((has_type x TYPE%counter!t%sm.t%CounterSM.t%Config.))
   :qid internal_counter__sm__CounterSM__Config_unbox_axiom_definition
   :skolemid skolem_internal_counter__sm__CounterSM__Config_unbox_axiom_definition
)))
(assert
 (has_type (Poly%counter!t%sm.t%CounterSM.t%Config. counter!t%sm.t%CounterSM.t%Config./initialize)
  TYPE%counter!t%sm.t%CounterSM.t%Config.
))
(assert
 (forall ((_0! counter!t%sm.t%CounterSM.t%State.)) (!
   (=>
    (has_type (Poly%counter!t%sm.t%CounterSM.t%State. _0!) TYPE%counter!t%sm.t%CounterSM.t%State.)
    (has_type (Poly%counter!t%sm.t%CounterSM.t%Config. (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params
       _0!
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%Config.
   ))
   :pattern ((has_type (Poly%counter!t%sm.t%CounterSM.t%Config. (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params
       _0!
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%Config.
   ))
   :qid internal_counter!t__sm.t__CounterSM.t__Config./dummy_to_use_type_params_constructor_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__Config./dummy_to_use_type_params_constructor_definition
)))
(assert
 (forall ((x counter!t%sm.t%CounterSM.t%Config.)) (!
   (= (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/0 x) (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/?0
     x
   ))
   :pattern ((counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/0 x))
   :qid internal_counter!t__sm.t__CounterSM.t__Config./dummy_to_use_type_params/0_accessor_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__Config./dummy_to_use_type_params/0_accessor_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%sm.t%CounterSM.t%Config.)
    (has_type (Poly%counter!t%sm.t%CounterSM.t%State. (counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/0
       (%Poly%counter!t%sm.t%CounterSM.t%Config. x)
      )
     ) TYPE%counter!t%sm.t%CounterSM.t%State.
   ))
   :pattern ((counter!t%sm.t%CounterSM.t%Config./dummy_to_use_type_params/0 (%Poly%counter!t%sm.t%CounterSM.t%Config.
      x
     )
    ) (has_type x TYPE%counter!t%sm.t%CounterSM.t%Config.)
   )
   :qid internal_counter!t__sm.t__CounterSM.t__Config./dummy_to_use_type_params/0_invariant_definition
   :skolemid skolem_internal_counter!t__sm.t__CounterSM.t__Config./dummy_to_use_type_params/0_invariant_definition
)))
(assert
 (forall ((x counter!t%plain.t%CState.)) (!
   (= x (%Poly%counter!t%plain.t%CState. (Poly%counter!t%plain.t%CState. x)))
   :pattern ((Poly%counter!t%plain.t%CState. x))
   :qid internal_counter__plain__CState_box_axiom_definition
   :skolemid skolem_internal_counter__plain__CState_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%plain.t%CState.)
    (= x (Poly%counter!t%plain.t%CState. (%Poly%counter!t%plain.t%CState. x)))
   )
   :pattern ((has_type x TYPE%counter!t%plain.t%CState.))
   :qid internal_counter__plain__CState_unbox_axiom_definition
   :skolemid skolem_internal_counter__plain__CState_unbox_axiom_definition
)))
(assert
 (forall ((_x! Int)) (!
   (=>
    (<= 0 _x!)
    (has_type (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState _x!))
     TYPE%counter!t%plain.t%CState.
   ))
   :pattern ((has_type (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
       _x!
      )
     ) TYPE%counter!t%plain.t%CState.
   ))
   :qid internal_counter!t__plain.t__CState./CState_constructor_definition
   :skolemid skolem_internal_counter!t__plain.t__CState./CState_constructor_definition
)))
(assert
 (forall ((x counter!t%plain.t%CState.)) (!
   (= (counter!t%plain.t%CState./CState/x x) (counter!t%plain.t%CState./CState/?x x))
   :pattern ((counter!t%plain.t%CState./CState/x x))
   :qid internal_counter!t__plain.t__CState./CState/x_accessor_definition
   :skolemid skolem_internal_counter!t__plain.t__CState./CState/x_accessor_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%counter!t%plain.t%CState.)
    (<= 0 (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. x)))
   )
   :pattern ((counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. x))
    (has_type x TYPE%counter!t%plain.t%CState.)
   )
   :qid internal_counter!t__plain.t__CState./CState/x_invariant_definition
   :skolemid skolem_internal_counter!t__plain.t__CState./CState/x_invariant_definition
)))
(assert
 (forall ((x t%tuple%0.)) (!
   (= x (%Poly%t%tuple%0. (Poly%t%tuple%0. x)))
   :pattern ((Poly%t%tuple%0. x))
   :qid internal_crate__tuple__0_box_axiom_definition
   :skolemid skolem_internal_crate__tuple__0_box_axiom_definition
)))
(assert
 (forall ((x Poly)) (!
   (=>
    (has_type x TYPE%t%tuple%0.)
    (= x (Poly%t%tuple%0. (%Poly%t%tuple%0. x)))
   )
   :pattern ((has_type x TYPE%t%tuple%0.))
   :qid internal_crate__tuple__0_unbox_axiom_definition
   :skolemid skolem_internal_crate__tuple__0_unbox_axiom_definition
)))
(assert
 (forall ((x t%tuple%0.)) (!
   (has_type (Poly%t%tuple%0. x) TYPE%t%tuple%0.)
   :pattern ((has_type (Poly%t%tuple%0. x) TYPE%t%tuple%0.))
   :qid internal_crate__tuple__0_has_type_always_definition
   :skolemid skolem_internal_crate__tuple__0_has_type_always_definition
)))

;; Trait-Bounds
(assert
 (forall ((Self%&. Dcr) (Self%& Type)) (!
   true
   :pattern ((tr_bound%core!t%marker.t%Tuple. Self%&. Self%&))
   :qid internal_core__marker__Tuple_trait_type_bounds_definition
   :skolemid skolem_internal_core__marker__Tuple_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type) (Args&. Dcr) (Args& Type)) (!
   (=>
    (tr_bound%core!t%ops.t%function.t%FnOnce. Self%&. Self%& Args&. Args&)
    (and
     (sized Args&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (sized (proj%%core!t%ops.t%function.t%FnOnce./Output Self%&. Self%& Args&. Args&))
   ))
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. Self%&. Self%& Args&. Args&))
   :qid internal_core__ops__function__FnOnce_trait_type_bounds_definition
   :skolemid skolem_internal_core__ops__function__FnOnce_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type) (Args&. Dcr) (Args& Type)) (!
   (=>
    (tr_bound%core!t%ops.t%function.t%FnMut. Self%&. Self%& Args&. Args&)
    (and
     (tr_bound%core!t%ops.t%function.t%FnOnce. Self%&. Self%& Args&. Args&)
     (sized Args&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
   ))
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. Self%&. Self%& Args&. Args&))
   :qid internal_core__ops__function__FnMut_trait_type_bounds_definition
   :skolemid skolem_internal_core__ops__function__FnMut_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type) (Args&. Dcr) (Args& Type)) (!
   (=>
    (tr_bound%core!t%ops.t%function.t%Fn. Self%&. Self%& Args&. Args&)
    (and
     (tr_bound%core!t%ops.t%function.t%FnMut. Self%&. Self%& Args&. Args&)
     (sized Args&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
   ))
   :pattern ((tr_bound%core!t%ops.t%function.t%Fn. Self%&. Self%& Args&. Args&))
   :qid internal_core__ops__function__Fn_trait_type_bounds_definition
   :skolemid skolem_internal_core__ops__function__Fn_trait_type_bounds_definition
)))
(assert
 (forall ((Self%&. Dcr) (Self%& Type)) (!
   true
   :pattern ((tr_bound%core!t%alloc.t%Allocator. Self%&. Self%&))
   :qid internal_core__alloc__Allocator_trait_type_bounds_definition
   :skolemid skolem_internal_core__alloc__Allocator_trait_type_bounds_definition
)))

;; Associated-Type-Impls
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (= (proj%%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&) (proj%%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&))
   :qid internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_true_definition
   :skolemid skolem_internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_true_definition
)))
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (= (proj%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&) (proj%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%core!t%ops.t%function.t%FnOnce./Output (REF F&.) F& A&. A&))
   :qid internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_false_definition
   :skolemid skolem_internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__2_assoc_type_impl_false_definition
)))
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (= (proj%%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&) (proj%%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&))
   :qid internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_true_definition
   :skolemid skolem_internal_proj____core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_true_definition
)))
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (= (proj%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&) (proj%core!t%ops.t%function.t%FnOnce./Output
      F&. F& A&. A&
   )))
   :pattern ((proj%core!t%ops.t%function.t%FnOnce./Output $ (MUTREF F&. F&) A&. A&))
   :qid internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_false_definition
   :skolemid skolem_internal_proj__core!t__ops.t__function.t__FnOnce./Output_core__ops__function__impls__impl&__4_assoc_type_impl_false_definition
)))
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnOnce. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (= (proj%%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&. Args&)
     (proj%%core!t%ops.t%function.t%FnOnce./Output F&. F& Args&. Args&)
   ))
   :pattern ((proj%%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&.
     Args&
   ))
   :qid internal_proj____core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_true_definition
   :skolemid skolem_internal_proj____core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_true_definition
)))
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnOnce. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (= (proj%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&. Args&)
     (proj%core!t%ops.t%function.t%FnOnce./Output F&. F& Args&. Args&)
   ))
   :pattern ((proj%core!t%ops.t%function.t%FnOnce./Output (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_proj__core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_false_definition
   :skolemid skolem_internal_proj__core!t__ops.t__function.t__FnOnce./Output_alloc__boxed__impl&__31_assoc_type_impl_false_definition
)))

;; Function-Decl counter::sm::CounterSM::State::increment
(declare-fun counter!t%sm.t%CounterSM.impl&%4.increment.? (Poly Poly) Bool)

;; Function-Decl counter::sm::CounterSM::State::stutter
(declare-fun counter!t%sm.t%CounterSM.impl&%4.stutter.? (Poly Poly) Bool)

;; Function-Decl counter::sm::CounterSM::State::next_by
(declare-fun counter!t%sm.t%CounterSM.impl&%4.next_by.? (Poly Poly Poly) Bool)

;; Function-Decl counter::sm::CounterSM::State::next
(declare-fun counter!t%sm.t%CounterSM.impl&%4.next.? (Poly Poly) Bool)

;; Function-Decl counter::sm::CounterSM::State::initialize
(declare-fun counter!t%sm.t%CounterSM.impl&%4.initialize.? (Poly) Bool)

;; Function-Decl counter::sm::CounterSM::State::init_by
(declare-fun counter!t%sm.t%CounterSM.impl&%4.init_by.? (Poly Poly) Bool)

;; Function-Decl counter::sm::CounterSM::State::init
(declare-fun counter!t%sm.t%CounterSM.impl&%4.init.? (Poly) Bool)

;; Function-Decl counter::plain::init
(declare-fun counter!t%plain.init.? (Poly) Bool)

;; Function-Decl counter::plain::incr
(declare-fun counter!t%plain.incr.? (Poly Poly) Bool)

;; Function-Decl counter::plain::stutter
(declare-fun counter!t%plain.stutter.? (Poly Poly) Bool)

;; Function-Decl counter::plain::next
(declare-fun counter!t%plain.next.? (Poly Poly) Bool)

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnOnce. $ (MUTREF F&. F&) A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. $ (MUTREF F&. F&) A&. A&))
   :qid internal_core__ops__function__impls__impl&__4_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__4_trait_impl_definition
)))

;; Broadcast vstd::function::axiom_fn_mut_call_requires
(assert
 (=>
  (fuel_bool fuel%vstd!t%function.axiom_fn_mut_call_requires.)
  (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (f! Poly) (args! Poly)) (!
    (=>
     (and
      (has_type f! (MUTREF F&. F&))
      (has_type args! Args&)
     )
     (=>
      (and
       (and
        (and
         (and
          (sized Args&.)
          (sized F&.)
         )
         (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
        )
        (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
       )
       (closure_req F& Args&. Args& (mut_ref_current% f!) args!)
      )
      (closure_req (MUTREF F&. F&) Args&. Args& f! args!)
    ))
    :pattern ((closure_req (MUTREF F&. F&) Args&. Args& f! args!))
    :qid user_vstd__function__axiom_fn_mut_call_requires_0
    :skolemid skolem_user_vstd__function__axiom_fn_mut_call_requires_0
))))

;; Broadcast vstd::function::axiom_fn_mut_call_ensures
(assert
 (=>
  (fuel_bool fuel%vstd!t%function.axiom_fn_mut_call_ensures.)
  (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (f! Poly) (args! Poly) (output!
     Poly
    )
   ) (!
    (=>
     (and
      (has_type f! (MUTREF F&. F&))
      (has_type args! Args&)
      (has_type output! (proj%core!t%ops.t%function.t%FnOnce./Output F&. F& Args&. Args&))
     )
     (=>
      (and
       (and
        (and
         (and
          (sized Args&.)
          (sized F&.)
         )
         (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
        )
        (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
       )
       (closure_ens (MUTREF F&. F&) Args&. Args& f! args! output!)
      )
      (closure_ens F& Args&. Args& (mut_ref_current% f!) args! output!)
    ))
    :pattern ((closure_ens (MUTREF F&. F&) Args&. Args& f! args! output!))
    :qid user_vstd__function__axiom_fn_mut_call_ensures_0
    :skolemid skolem_user_vstd__function__axiom_fn_mut_call_ensures_0
))))

;; Broadcast vstd::function::axiom_fn_mut_call_opens_invariants
(assert
 (=>
  (fuel_bool fuel%vstd!t%function.axiom_fn_mut_call_opens_invariants.)
  (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (I&. Dcr) (I& Type) (f! Poly)
    (args! Poly)
   ) (!
    (=>
     (and
      (has_type f! (MUTREF F&. F&))
      (has_type args! Args&)
     )
     (=>
      (and
       (and
        (and
         (and
          (sized Args&.)
          (sized F&.)
         )
         (sized I&.)
        )
        (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
       )
       (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
      )
      (= (closure_opens_invariants (MUTREF F&. F&) Args&. Args& I&. I& f! args!) (closure_opens_invariants
        F& Args&. Args& I&. I& (mut_ref_current% f!) args!
    ))))
    :pattern ((closure_opens_invariants (MUTREF F&. F&) Args&. Args& I&. I& f! args!))
    :qid user_vstd__function__axiom_fn_mut_call_opens_invariants_0
    :skolemid skolem_user_vstd__function__axiom_fn_mut_call_opens_invariants_0
))))

;; Trait-Impl-Axiom
(assert
 (tr_bound%core!t%marker.t%Tuple. $ TYPE%t%tuple%0.)
)

;; Function-Axioms counter::sm::CounterSM::State::increment
(assert
 (fuel_bool_default fuel%counter!t%sm.t%CounterSM.impl&%4.increment.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.increment.)
  (forall ((pre! Poly) (post! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.increment.? pre! post!) (let
      ((update_tmp_x$ (nClip (Add (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
            pre!
           )
          ) 1
      ))))
      (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
         post!
        )
       ) update_tmp_x$
    )))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.increment.? pre! post!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.increment.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.increment.?_definition
))))

;; Function-Axioms counter::sm::CounterSM::State::stutter
(assert
 (fuel_bool_default fuel%counter!t%sm.t%CounterSM.impl&%4.stutter.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.stutter.)
  (forall ((pre! Poly) (post! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.stutter.? pre! post!) (let
      ((update_tmp_x$ (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
          pre!
      ))))
      (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
         post!
        )
       ) update_tmp_x$
    )))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.stutter.? pre! post!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.stutter.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.stutter.?_definition
))))

;; Function-Axioms counter::sm::CounterSM::State::next_by
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.next_by.)
  (forall ((pre! Poly) (post! Poly) (step! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.next_by.? pre! post! step!) (ite
      (is-counter!t%sm.t%CounterSM.t%Step./increment (%Poly%counter!t%sm.t%CounterSM.t%Step.
        step!
      ))
      (counter!t%sm.t%CounterSM.impl&%4.increment.? pre! post!)
      (and
       (is-counter!t%sm.t%CounterSM.t%Step./stutter (%Poly%counter!t%sm.t%CounterSM.t%Step.
         step!
       ))
       (counter!t%sm.t%CounterSM.impl&%4.stutter.? pre! post!)
    )))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.next_by.? pre! post! step!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.next_by.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.next_by.?_definition
))))

;; Function-Axioms counter::sm::CounterSM::State::next
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.next.)
  (forall ((pre! Poly) (post! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.next.? pre! post!) (exists ((step$ Poly)) (!
       (and
        (has_type step$ TYPE%counter!t%sm.t%CounterSM.t%Step.)
        (counter!t%sm.t%CounterSM.impl&%4.next_by.? pre! post! step$)
       )
       :pattern ((counter!t%sm.t%CounterSM.impl&%4.next_by.? pre! post! step$))
       :qid user_counter__sm__CounterSM__State__next_0
       :skolemid skolem_user_counter__sm__CounterSM__State__next_0
    )))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.next.? pre! post!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.next.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.next.?_definition
))))

;; Function-Axioms counter::sm::CounterSM::State::initialize
(assert
 (fuel_bool_default fuel%counter!t%sm.t%CounterSM.impl&%4.initialize.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.initialize.)
  (forall ((post! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.initialize.? post!) (let
      ((update_tmp_x$ 0))
      (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
         post!
        )
       ) update_tmp_x$
    )))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.initialize.? post!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.initialize.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.initialize.?_definition
))))

;; Function-Axioms counter::sm::CounterSM::State::init_by
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.init_by.)
  (forall ((post! Poly) (step! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.init_by.? post! step!) (and
      (is-counter!t%sm.t%CounterSM.t%Config./initialize (%Poly%counter!t%sm.t%CounterSM.t%Config.
        step!
      ))
      (counter!t%sm.t%CounterSM.impl&%4.initialize.? post!)
    ))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.init_by.? post! step!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.init_by.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.init_by.?_definition
))))

;; Function-Axioms counter::sm::CounterSM::State::init
(assert
 (=>
  (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.init.)
  (forall ((post! Poly)) (!
    (= (counter!t%sm.t%CounterSM.impl&%4.init.? post!) (exists ((step$ Poly)) (!
       (and
        (has_type step$ TYPE%counter!t%sm.t%CounterSM.t%Config.)
        (counter!t%sm.t%CounterSM.impl&%4.init_by.? post! step$)
       )
       :pattern ((counter!t%sm.t%CounterSM.impl&%4.init_by.? post! step$))
       :qid user_counter__sm__CounterSM__State__init_0
       :skolemid skolem_user_counter__sm__CounterSM__State__init_0
    )))
    :pattern ((counter!t%sm.t%CounterSM.impl&%4.init.? post!))
    :qid internal_counter!t__sm.t__CounterSM.impl&__4.init.?_definition
    :skolemid skolem_internal_counter!t__sm.t__CounterSM.impl&__4.init.?_definition
))))

;; Function-Axioms counter::plain::init
(assert
 (fuel_bool_default fuel%counter!t%plain.init.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.init.)
  (forall ((s! Poly)) (!
    (= (counter!t%plain.init.? s!) (= (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState.
        s!
       )
      ) 0
    ))
    :pattern ((counter!t%plain.init.? s!))
    :qid internal_counter!t__plain.init.?_definition
    :skolemid skolem_internal_counter!t__plain.init.?_definition
))))

;; Function-Axioms counter::plain::incr
(assert
 (fuel_bool_default fuel%counter!t%plain.incr.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.incr.)
  (forall ((s! Poly) (t! Poly)) (!
    (= (counter!t%plain.incr.? s! t!) (= (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState.
        t!
       )
      ) (nClip (Add (counter!t%plain.t%CState./CState/x (%Poly%counter!t%plain.t%CState. s!))
        1
    ))))
    :pattern ((counter!t%plain.incr.? s! t!))
    :qid internal_counter!t__plain.incr.?_definition
    :skolemid skolem_internal_counter!t__plain.incr.?_definition
))))

;; Function-Axioms counter::plain::stutter
(assert
 (fuel_bool_default fuel%counter!t%plain.stutter.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.stutter.)
  (forall ((s! Poly) (t! Poly)) (!
    (= (counter!t%plain.stutter.? s! t!) (= t! s!))
    :pattern ((counter!t%plain.stutter.? s! t!))
    :qid internal_counter!t__plain.stutter.?_definition
    :skolemid skolem_internal_counter!t__plain.stutter.?_definition
))))

;; Function-Axioms counter::plain::next
(assert
 (fuel_bool_default fuel%counter!t%plain.next.)
)
(assert
 (=>
  (fuel_bool fuel%counter!t%plain.next.)
  (forall ((s! Poly) (t! Poly)) (!
    (= (counter!t%plain.next.? s! t!) (or
      (counter!t%plain.incr.? s! t!)
      (counter!t%plain.stutter.? s! t!)
    ))
    :pattern ((counter!t%plain.next.? s! t!))
    :qid internal_counter!t__plain.next.?_definition
    :skolemid skolem_internal_counter!t__plain.next.?_definition
))))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnOnce. (REF F&.) F& A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. (REF F&.) F& A&. A&))
   :qid internal_core__ops__function__impls__impl&__2_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__2_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnMut. (REF F&.) F& A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. (REF F&.) F& A&. A&))
   :qid internal_core__ops__function__impls__impl&__1_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__1_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%Fn. (REF F&.) F& A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%Fn. (REF F&.) F& A&. A&))
   :qid internal_core__ops__function__impls__impl&__0_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__0_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnOnce. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnOnce. (BOX A&. A& F&.) F& Args&. Args&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnOnce. (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_alloc__boxed__impl&__31_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__31_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnMut. (BOX A&. A& F&.) F& Args&. Args&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_alloc__boxed__impl&__32_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__32_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((Args&. Dcr) (Args& Type) (F&. Dcr) (F& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized Args&.)
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. Args&. Args&)
     (tr_bound%core!t%ops.t%function.t%Fn. F&. F& Args&. Args&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%Fn. (BOX A&. A& F&.) F& Args&. Args&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%Fn. (BOX A&. A& F&.) F& Args&. Args&))
   :qid internal_alloc__boxed__impl&__33_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__33_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type) (F&. Dcr) (F& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%marker.t%Tuple. A&. A&)
     (tr_bound%core!t%ops.t%function.t%FnMut. F&. F& A&. A&)
    )
    (tr_bound%core!t%ops.t%function.t%FnMut. $ (MUTREF F&. F&) A&. A&)
   )
   :pattern ((tr_bound%core!t%ops.t%function.t%FnMut. $ (MUTREF F&. F&) A&. A&))
   :qid internal_core__ops__function__impls__impl&__3_trait_impl_definition
   :skolemid skolem_internal_core__ops__function__impls__impl&__3_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type)) (!
   (=>
    (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    (tr_bound%core!t%alloc.t%Allocator. (REF A&.) A&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (REF A&.) A&))
   :qid internal_core__alloc__impl&__2_trait_impl_definition
   :skolemid skolem_internal_core__alloc__impl&__2_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((A&. Dcr) (A& Type)) (!
   (=>
    (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    (tr_bound%core!t%alloc.t%Allocator. $ (MUTREF A&. A&))
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. $ (MUTREF A&. A&)))
   :qid internal_core__alloc__impl&__3_trait_impl_definition
   :skolemid skolem_internal_core__alloc__impl&__3_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((T&. Dcr) (T& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%alloc.t%Allocator. T&. T&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%alloc.t%Allocator. (BOX A&. A& T&.) T&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (BOX A&. A& T&.) T&))
   :qid internal_alloc__boxed__impl&__49_trait_impl_definition
   :skolemid skolem_internal_alloc__boxed__impl&__49_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((T&. Dcr) (T& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%alloc.t%Allocator. T&. T&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%alloc.t%Allocator. (RC A&. A& T&.) T&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (RC A&. A& T&.) T&))
   :qid internal_alloc__rc__impl&__115_trait_impl_definition
   :skolemid skolem_internal_alloc__rc__impl&__115_trait_impl_definition
)))

;; Trait-Impl-Axiom
(assert
 (forall ((T&. Dcr) (T& Type) (A&. Dcr) (A& Type)) (!
   (=>
    (and
     (sized A&.)
     (tr_bound%core!t%alloc.t%Allocator. T&. T&)
     (tr_bound%core!t%alloc.t%Allocator. A&. A&)
    )
    (tr_bound%core!t%alloc.t%Allocator. (ARC A&. A& T&.) T&)
   )
   :pattern ((tr_bound%core!t%alloc.t%Allocator. (ARC A&. A& T&.) T&))
   :qid internal_alloc__sync__impl&__117_trait_impl_definition
   :skolemid skolem_internal_alloc__sync__impl&__117_trait_impl_definition
)))

;; Function-Specs counter::sm::sm_matches_plain
(declare-fun ens%counter!t%sm.sm_matches_plain. (counter!t%sm.t%CounterSM.t%State.
  counter!t%sm.t%CounterSM.t%State.
 ) Bool
)
(assert
 (forall ((s! counter!t%sm.t%CounterSM.t%State.) (t! counter!t%sm.t%CounterSM.t%State.))
  (!
   (= (ens%counter!t%sm.sm_matches_plain. s! t!) (and
     (= (counter!t%sm.t%CounterSM.impl&%4.init.? (Poly%counter!t%sm.t%CounterSM.t%State.
        s!
       )
      ) (counter!t%plain.init.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
         (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
             (Poly%counter!t%sm.t%CounterSM.t%State. s!)
     ))))))))
     (= (counter!t%sm.t%CounterSM.impl&%4.next.? (Poly%counter!t%sm.t%CounterSM.t%State.
        s!
       ) (Poly%counter!t%sm.t%CounterSM.t%State. t!)
      ) (counter!t%plain.next.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
         (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
             (Poly%counter!t%sm.t%CounterSM.t%State. s!)
        )))))
       ) (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState (%I (I (counter!t%sm.t%CounterSM.t%State./State/x
            (%Poly%counter!t%sm.t%CounterSM.t%State. (Poly%counter!t%sm.t%CounterSM.t%State. t!))
   )))))))))
   :pattern ((ens%counter!t%sm.sm_matches_plain. s! t!))
   :qid internal_ens__counter!t__sm.sm_matches_plain._definition
   :skolemid skolem_internal_ens__counter!t__sm.sm_matches_plain._definition
)))

;; Function-Def counter::sm::sm_matches_plain
;; counter.rs:86:5: 86:76 (#0)
(push)
 (get-info :all-statistics)
 (declare-const s! counter!t%sm.t%CounterSM.t%State.)
 (declare-const t! counter!t%sm.t%CounterSM.t%State.)
 (declare-const step@ counter!t%sm.t%CounterSM.t%Config.)
 (declare-const tmp%1 Bool)
 (declare-const step$2@ counter!t%sm.t%CounterSM.t%Step.)
 (declare-const tmp%2 Bool)
 (declare-const tmp%3 Bool)
 (declare-const tmp%4 Bool)
 (declare-const tmp%5 Bool)
 (assert
  fuel_defaults
 )
 (assert
  (has_type (Poly%counter!t%sm.t%CounterSM.t%State. s!) TYPE%counter!t%sm.t%CounterSM.t%State.)
 )
 (assert
  (has_type (Poly%counter!t%sm.t%CounterSM.t%State. t!) TYPE%counter!t%sm.t%CounterSM.t%State.)
 )
 (declare-fun %%choose%%0 (Type Poly Poly) Poly)
 (assert
  (forall ((%%hole%%0 Type) (%%hole%%1 Poly) (%%hole%%2 Poly)) (!
    (=>
     (exists ((step$1 Poly)) (!
       (and
        (has_type step$1 %%hole%%0)
        (counter!t%sm.t%CounterSM.impl&%4.init_by.? %%hole%%1 step$1)
       )
       :pattern ((counter!t%sm.t%CounterSM.impl&%4.init_by.? %%hole%%2 step$1))
       :qid user_counter__sm__sm_matches_plain_0
       :skolemid skolem_user_counter__sm__sm_matches_plain_0
     ))
     (exists ((step$1 Poly)) (!
       (and
        (and
         (has_type step$1 %%hole%%0)
         (counter!t%sm.t%CounterSM.impl&%4.init_by.? %%hole%%1 step$1)
        )
        (= (%%choose%%0 %%hole%%0 %%hole%%1 %%hole%%2) step$1)
       )
       :pattern ((counter!t%sm.t%CounterSM.impl&%4.init_by.? %%hole%%2 step$1))
    )))
    :pattern ((%%choose%%0 %%hole%%0 %%hole%%1 %%hole%%2))
 )))
 (declare-fun %%choose%%1 (Type Poly Poly Poly Poly) Poly)
 (assert
  (forall ((%%hole%%0 Type) (%%hole%%1 Poly) (%%hole%%2 Poly) (%%hole%%3 Poly) (%%hole%%4
     Poly
    )
   ) (!
    (=>
     (exists ((step$3 Poly)) (!
       (and
        (has_type step$3 %%hole%%0)
        (counter!t%sm.t%CounterSM.impl&%4.next_by.? %%hole%%1 %%hole%%2 step$3)
       )
       :pattern ((counter!t%sm.t%CounterSM.impl&%4.next_by.? %%hole%%3 %%hole%%4 step$3))
       :qid user_counter__sm__sm_matches_plain_1
       :skolemid skolem_user_counter__sm__sm_matches_plain_1
     ))
     (exists ((step$3 Poly)) (!
       (and
        (and
         (has_type step$3 %%hole%%0)
         (counter!t%sm.t%CounterSM.impl&%4.next_by.? %%hole%%1 %%hole%%2 step$3)
        )
        (= (%%choose%%1 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3 %%hole%%4) step$3)
       )
       :pattern ((counter!t%sm.t%CounterSM.impl&%4.next_by.? %%hole%%3 %%hole%%4 step$3))
    )))
    :pattern ((%%choose%%1 %%hole%%0 %%hole%%1 %%hole%%2 %%hole%%3 %%hole%%4))
 )))
 (declare-const %%switch_label%%0 Bool)
 (declare-const %%switch_label%%1 Bool)
 (declare-const %%switch_label%%2 Bool)
 (declare-const %%switch_label%%3 Bool)
 (declare-const %%switch_label%%4 Bool)
 (declare-const %%switch_label%%5 Bool)
 (declare-const %%switch_label%%6 Bool)
 (declare-const %%switch_label%%7 Bool)
 ;; assertion failed
 (declare-const %%location_label%%0 Bool)
 ;; assertion failed
 (declare-const %%location_label%%1 Bool)
 ;; assertion failed
 (declare-const %%location_label%%2 Bool)
 ;; assertion failed
 (declare-const %%location_label%%3 Bool)
 ;; assertion failed
 (declare-const %%location_label%%4 Bool)
 ;; postcondition not satisfied
 (declare-const %%location_label%%5 Bool)
 ;; postcondition not satisfied
 (declare-const %%location_label%%6 Bool)
 (assert
  (not (=>
    (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.init.)
    (=>
     (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.init_by.)
     (=>
      (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.next.)
      (=>
       (fuel_bool fuel%counter!t%sm.t%CounterSM.impl&%4.next_by.)
       (or
        (and
         (=>
          (counter!t%sm.t%CounterSM.impl&%4.init.? (Poly%counter!t%sm.t%CounterSM.t%State. s!))
          (=>
           (= step@ (%Poly%counter!t%sm.t%CounterSM.t%Config. (as_type (%%choose%%0 TYPE%counter!t%sm.t%CounterSM.t%Config.
               (Poly%counter!t%sm.t%CounterSM.t%State. s!) (Poly%counter!t%sm.t%CounterSM.t%State.
                s!
               )
              ) TYPE%counter!t%sm.t%CounterSM.t%Config.
           )))
           (or
            (and
             (=>
              (is-counter!t%sm.t%CounterSM.t%Config./initialize step@)
              %%switch_label%%7
             )
             (=>
              (not (is-counter!t%sm.t%CounterSM.t%Config./initialize step@))
              %%switch_label%%7
            ))
            (and
             (not %%switch_label%%7)
             %%switch_label%%6
         ))))
         (=>
          (not (counter!t%sm.t%CounterSM.impl&%4.init.? (Poly%counter!t%sm.t%CounterSM.t%State.
             s!
          )))
          %%switch_label%%6
        ))
        (and
         (not %%switch_label%%6)
         (or
          (and
           (=>
            (counter!t%plain.init.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
               (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                   (Poly%counter!t%sm.t%CounterSM.t%State. s!)
            )))))))
            (=>
             (= tmp%1 (counter!t%sm.t%CounterSM.impl&%4.init_by.? (Poly%counter!t%sm.t%CounterSM.t%State.
                s!
               ) (Poly%counter!t%sm.t%CounterSM.t%Config. counter!t%sm.t%CounterSM.t%Config./initialize)
             ))
             (and
              (=>
               %%location_label%%0
               tmp%1
              )
              (=>
               tmp%1
               %%switch_label%%5
           ))))
           (=>
            (not (counter!t%plain.init.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
                (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                    (Poly%counter!t%sm.t%CounterSM.t%State. s!)
            ))))))))
            %%switch_label%%5
          ))
          (and
           (not %%switch_label%%5)
           (or
            (and
             (=>
              (counter!t%sm.t%CounterSM.impl&%4.next.? (Poly%counter!t%sm.t%CounterSM.t%State. s!)
               (Poly%counter!t%sm.t%CounterSM.t%State. t!)
              )
              (=>
               (= step$2@ (%Poly%counter!t%sm.t%CounterSM.t%Step. (as_type (%%choose%%1 TYPE%counter!t%sm.t%CounterSM.t%Step.
                   (Poly%counter!t%sm.t%CounterSM.t%State. s!) (Poly%counter!t%sm.t%CounterSM.t%State.
                    t!
                   ) (Poly%counter!t%sm.t%CounterSM.t%State. s!) (Poly%counter!t%sm.t%CounterSM.t%State.
                    t!
                   )
                  ) TYPE%counter!t%sm.t%CounterSM.t%Step.
               )))
               (or
                (and
                 (=>
                  (is-counter!t%sm.t%CounterSM.t%Step./increment step$2@)
                  %%switch_label%%3
                 )
                 (=>
                  (not (is-counter!t%sm.t%CounterSM.t%Step./increment step$2@))
                  (or
                   (and
                    (=>
                     (is-counter!t%sm.t%CounterSM.t%Step./stutter step$2@)
                     %%switch_label%%4
                    )
                    (=>
                     (not (is-counter!t%sm.t%CounterSM.t%Step./stutter step$2@))
                     %%switch_label%%4
                   ))
                   (and
                    (not %%switch_label%%4)
                    %%switch_label%%3
                ))))
                (and
                 (not %%switch_label%%3)
                 %%switch_label%%2
             ))))
             (=>
              (not (counter!t%sm.t%CounterSM.impl&%4.next.? (Poly%counter!t%sm.t%CounterSM.t%State.
                 s!
                ) (Poly%counter!t%sm.t%CounterSM.t%State. t!)
              ))
              %%switch_label%%2
            ))
            (and
             (not %%switch_label%%2)
             (or
              (and
               (=>
                (counter!t%plain.next.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
                   (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                       (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                  )))))
                 ) (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState (%I (I (counter!t%sm.t%CounterSM.t%State./State/x
                      (%Poly%counter!t%sm.t%CounterSM.t%State. (Poly%counter!t%sm.t%CounterSM.t%State. t!))
                ))))))
                (or
                 (and
                  (=>
                   (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                      (Poly%counter!t%sm.t%CounterSM.t%State. t!)
                     )
                    ) (nClip (Add (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                        (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                       )
                      ) 1
                   )))
                   (=>
                    (= tmp%2 (counter!t%sm.t%CounterSM.impl&%4.next_by.? (Poly%counter!t%sm.t%CounterSM.t%State.
                       s!
                      ) (Poly%counter!t%sm.t%CounterSM.t%State. t!) (Poly%counter!t%sm.t%CounterSM.t%Step.
                       counter!t%sm.t%CounterSM.t%Step./increment
                    )))
                    (and
                     (=>
                      %%location_label%%1
                      tmp%2
                     )
                     (=>
                      tmp%2
                      %%switch_label%%1
                  ))))
                  (=>
                   (not (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                       (Poly%counter!t%sm.t%CounterSM.t%State. t!)
                      )
                     ) (nClip (Add (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                         (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                        )
                       ) 1
                   ))))
                   (=>
                    (= tmp%3 (= (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                        (Poly%counter!t%sm.t%CounterSM.t%State. t!)
                       )
                      ) (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                        (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                    ))))
                    (and
                     (=>
                      %%location_label%%2
                      tmp%3
                     )
                     (=>
                      tmp%3
                      (=>
                       (= tmp%4 (ext_eq false TYPE%counter!t%sm.t%CounterSM.t%State. (Poly%counter!t%sm.t%CounterSM.t%State.
                          s!
                         ) (Poly%counter!t%sm.t%CounterSM.t%State. t!)
                       ))
                       (and
                        (=>
                         %%location_label%%3
                         tmp%4
                        )
                        (=>
                         tmp%4
                         (=>
                          (= tmp%5 (counter!t%sm.t%CounterSM.impl&%4.next_by.? (Poly%counter!t%sm.t%CounterSM.t%State.
                             s!
                            ) (Poly%counter!t%sm.t%CounterSM.t%State. t!) (Poly%counter!t%sm.t%CounterSM.t%Step.
                             counter!t%sm.t%CounterSM.t%Step./stutter
                          )))
                          (and
                           (=>
                            %%location_label%%4
                            tmp%5
                           )
                           (=>
                            tmp%5
                            %%switch_label%%1
                 )))))))))))
                 (and
                  (not %%switch_label%%1)
                  %%switch_label%%0
               )))
               (=>
                (not (counter!t%plain.next.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
                    (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                        (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                   )))))
                  ) (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState (%I (I (counter!t%sm.t%CounterSM.t%State./State/x
                       (%Poly%counter!t%sm.t%CounterSM.t%State. (Poly%counter!t%sm.t%CounterSM.t%State. t!))
                )))))))
                %%switch_label%%0
              ))
              (and
               (not %%switch_label%%0)
               (and
                (=>
                 %%location_label%%5
                 (= (counter!t%sm.t%CounterSM.impl&%4.init.? (Poly%counter!t%sm.t%CounterSM.t%State.
                    s!
                   )
                  ) (counter!t%plain.init.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
                     (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                         (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                )))))))))
                (=>
                 %%location_label%%6
                 (= (counter!t%sm.t%CounterSM.impl&%4.next.? (Poly%counter!t%sm.t%CounterSM.t%State.
                    s!
                   ) (Poly%counter!t%sm.t%CounterSM.t%State. t!)
                  ) (counter!t%plain.next.? (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState
                     (%I (I (counter!t%sm.t%CounterSM.t%State./State/x (%Poly%counter!t%sm.t%CounterSM.t%State.
                         (Poly%counter!t%sm.t%CounterSM.t%State. s!)
                    )))))
                   ) (Poly%counter!t%plain.t%CState. (counter!t%plain.t%CState./CState (%I (I (counter!t%sm.t%CounterSM.t%State./State/x
                        (%Poly%counter!t%sm.t%CounterSM.t%State. (Poly%counter!t%sm.t%CounterSM.t%State. t!))
 )))))))))))))))))))))))
 (get-info :all-statistics)
 (get-info :version)
 (set-option :rlimit 30000000)
 (check-sat)
 (set-option :rlimit 0)
 (get-info :all-statistics)
(pop)
