# Origin of the published modules

These four modules are copied, without any change, from the directory
[`specifications/locks_auxiliary_vars`](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/locks_auxiliary_vars)
of the repository [tlaplus/Examples](https://github.com/tlaplus/Examples), commit
`59fd4c8af32d7e4d6787a5547a8955a0e0aa893e`. That directory names the author and the Master's thesis from which they
come (<http://hdl.handle.net/2268.2/23374>).

| SHA-256 | File |
|---|---|
| `f10562642cb5d9cb6a3d3912d93917fa692a97ab9a879fa3b3f2c7989098765f` | `Lock.tla` |
| `a34543670fc7fb46332624aa46ab6f350b67de5f0ffb59ec0b1c50cfe3500d10` | `LockHS.tla` |
| `0cad3a0a34bdf495606aa0b3a27d58d2a6568b4d1a4fe4bdc4b45d723a90cba7` | `Peterson.tla` |
| `4556219687510d41abfeb20587260278346b17ffa9cfff24142d6c089d8ba834` | `Stuttering.tla` |

The module `Stuttering` was written for *Auxiliary Variables in TLA+* (Lamport, Merz). The author of the example has
changed it, as explained at its end.

`LockHSBad.tla` is `LockHS.tla` with the changes that its header lists. It was made for this directory, and does not come
from the author of the example. The other files of this directory are not copies.

## Licence of these modules, and of `LockHSBad.tla`

All these TLA+ examples are licensed under the MIT License.

> Copyright (c) 2016: The TLA+ project and other contributors:
> https://github.com/tlaplus/Examples/graphs/contributors
>
>
> Permission is hereby granted, free of charge, to any person obtaining
> a copy of this software and associated documentation files (the
> "Software"), to deal in the Software without restriction, including
> without limitation the rights to use, copy, modify, merge, publish,
> distribute, sublicense, and/or sell copies of the Software, and to
> permit persons to whom the Software is furnished to do so, subject to
> the following conditions:
>
> The above copyright notice and this permission notice shall be
> included in all copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
> EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
> MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
> NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE
> LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
> OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
> WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
